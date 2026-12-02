//! Scalar expressions: `sqlparser` expressions to positional [`RawExpr`]s.

use sqlparser::ast::{
    BinaryOperator, CaseWhen, CastKind, DuplicateTreatment, Expr, Function, FunctionArg,
    FunctionArgExpr, FunctionArguments, InTarget, ObjectNamePart, UnaryOperator, Value,
};

use super::scope::Scope;
use super::types::column_type;
use super::{Result, ident_name, refuse, unsupported};
use crate::raw::{Literal, Operator, RawExpr};
use crate::util::variant_name;

/// Translates `e`, whose columns are resolved in `scope`.
#[expect(
    clippy::too_many_lines,
    reason = "the exhaustive list of unsupported variants"
)]
pub(crate) fn expr(scope: &Scope, e: &Expr) -> Result<RawExpr> {
    let sub = |e: &Expr| expr(scope, e).map(Box::new);
    match e {
        Expr::Identifier(ident) => Ok(RawExpr::col(scope.resolve(None, &ident_name(ident))?)),
        Expr::CompoundIdentifier(parts) => match parts.as_slice() {
            [table, column] => Ok(RawExpr::col(
                scope.resolve(Some(&ident_name(table)), &ident_name(column))?,
            )),
            _ => unsupported("qualified column name"),
        },
        Expr::Nested(inner) => expr(scope, inner),
        Expr::Value(value) => literal(&value.value),
        Expr::IsNull(a) => Ok(RawExpr::IsNull(sub(a)?)),
        Expr::IsNotNull(a) => Ok(RawExpr::Not(Box::new(RawExpr::IsNull(sub(a)?)))),
        Expr::IsNotDistinctFrom(a, b) => Ok(RawExpr::NotDistinct(sub(a)?, sub(b)?)),
        Expr::IsDistinctFrom(a, b) => Ok(RawExpr::Not(Box::new(RawExpr::NotDistinct(
            sub(a)?,
            sub(b)?,
        )))),
        Expr::BinaryOp { left, op, right } => {
            let op = binary(op)?;
            // `a = b < c` nests differently in different engines, and ISO SQL's <comparison
            // predicate> takes no comparison as an unparenthesized operand.
            if op.is_comparison() && (is_comparison(left) || is_comparison(right)) {
                return unsupported("chained comparison");
            }
            Ok(op.apply(expr(scope, left)?, expr(scope, right)?))
        }
        Expr::UnaryOp { op, expr: a } => match op {
            UnaryOperator::Plus => Ok(RawExpr::op(Operator::Pos, vec![expr(scope, a)?])),
            UnaryOperator::Minus => {
                // PostgreSQL's grammar folds `-2147483648` into `int4` `i32::MIN` and
                // `-9223372036854775808` into `int8` `i64::MIN` (`doNegate` in `gram.y`),
                // whereas `-(2147483648)` stays unary minus on `int8`.
                if let Expr::Value(v) = a.as_ref()
                    && let Value::Number(text, false) = &v.value
                {
                    if text == "2147483648" {
                        return Ok(RawExpr::Lit(Literal::Int4(i32::MIN)));
                    }
                    if text == "9223372036854775808" {
                        return Ok(RawExpr::Lit(Literal::Int(i64::MIN)));
                    }
                }
                Ok(RawExpr::op(Operator::Neg, vec![expr(scope, a)?]))
            }
            UnaryOperator::Not => Ok(RawExpr::Not(sub(a)?)),
            UnaryOperator::AtDashAt
            | UnaryOperator::BangNot
            | UnaryOperator::BitwiseNot
            | UnaryOperator::DoubleAt
            | UnaryOperator::Hash
            | UnaryOperator::PGAbs
            | UnaryOperator::PGCubeRoot
            | UnaryOperator::PGPostfixFactorial
            | UnaryOperator::PGPrefixFactorial
            | UnaryOperator::PGSquareRoot
            | UnaryOperator::QuestionDash
            | UnaryOperator::QuestionPipe => {
                unsupported(format!("unary operator {}", variant_name(op)))
            }
        },
        Expr::Cast {
            kind,
            expr: inner,
            data_type,
            format,
        } => {
            refuse(format.is_some(), "cast format")?;
            match kind {
                CastKind::Cast | CastKind::DoubleColon => {}
                CastKind::TryCast | CastKind::SafeCast => {
                    return unsupported(format!("cast {}", variant_name(kind)));
                }
            }
            let (ty, max_chars) = column_type(data_type)?;
            refuse(max_chars.is_some(), "cast with length limit")?;
            Ok(RawExpr::Cast {
                expr: sub(inner)?,
                ty,
            })
        }
        Expr::Between {
            expr: a,
            negated,
            low,
            high,
        } => {
            // `a BETWEEN l AND h` is `a >= l AND a <= h` (ISO 9075-2, 8.3).
            let a = expr(scope, a)?;
            let between = RawExpr::And(
                Box::new(RawExpr::op(
                    Operator::Ge,
                    vec![a.clone(), expr(scope, low)?],
                )),
                Box::new(RawExpr::op(Operator::Le, vec![a, expr(scope, high)?])),
            );
            Ok(negate_if(*negated, between))
        }
        Expr::In {
            expr: a,
            target,
            negated,
            global,
        } => {
            refuse(*global, "in GLOBAL")?;
            match target {
                InTarget::List(list) => {
                    // `IN (list)` is a dialect function, tested value first (SPEC §4.2).
                    let mut args = vec![expr(scope, a)?];
                    for item in list {
                        args.push(expr(scope, item)?);
                    }
                    Ok(negate_if(*negated, RawExpr::op(Operator::In, args)))
                }
                InTarget::Subquery(_) => unsupported("in subquery"),
                InTarget::Unnest(_) | InTarget::Table { .. } => {
                    unsupported(format!("in {}", variant_name(target)))
                }
            }
        }
        Expr::Case {
            operand,
            conditions,
            else_result,
            case_token: _,
            end_token: _,
        } => case(
            scope,
            operand.as_deref(),
            conditions,
            else_result.as_deref(),
        ),
        Expr::Function(f) => function(scope, f),
        Expr::Exists { .. } => unsupported("exists"),
        Expr::Subquery(_) => unsupported("scalar subquery"),
        Expr::CompoundFieldAccess { .. }
        | Expr::JsonAccess { .. }
        | Expr::IsFalse(..)
        | Expr::IsNotFalse(..)
        | Expr::IsTrue(..)
        | Expr::IsNotTrue(..)
        | Expr::IsUnknown(..)
        | Expr::IsNotUnknown(..)
        | Expr::IsJson { .. }
        | Expr::IsNormalized { .. }
        | Expr::Like { .. }
        | Expr::ILike { .. }
        | Expr::SimilarTo { .. }
        | Expr::RLike { .. }
        | Expr::AnyOp { .. }
        | Expr::AllOp { .. }
        | Expr::Convert { .. }
        | Expr::AtTimeZone { .. }
        | Expr::Extract { .. }
        | Expr::Ceil { .. }
        | Expr::Floor { .. }
        | Expr::Position { .. }
        | Expr::Substring { .. }
        | Expr::Trim { .. }
        | Expr::Overlay { .. }
        | Expr::Collate { .. }
        | Expr::Prefixed { .. }
        | Expr::TypedString(..)
        | Expr::GroupingSets(..)
        | Expr::Cube(..)
        | Expr::Rollup(..)
        | Expr::Tuple(..)
        | Expr::Struct { .. }
        | Expr::Named { .. }
        | Expr::Dictionary(..)
        | Expr::Map(..)
        | Expr::Array(..)
        | Expr::Interval(..)
        | Expr::MatchAgainst { .. }
        | Expr::Wildcard(..)
        | Expr::QualifiedWildcard(..)
        | Expr::OuterJoin(..)
        | Expr::Prior(..)
        | Expr::Lambda(..)
        | Expr::MemberOf(..) => unsupported(format!("expression {}", variant_name(e))),
    }
}

fn negate_if(negated: bool, e: RawExpr) -> RawExpr {
    if negated {
        RawExpr::Not(Box::new(e))
    } else {
        e
    }
}

fn literal(value: &Value) -> Result<RawExpr> {
    match value {
        Value::Null => Ok(RawExpr::Null(())),
        Value::Boolean(b) => Ok(RawExpr::Lit(Literal::Bool(*b))),
        Value::SingleQuotedString(s) => Ok(RawExpr::Lit(Literal::Text(s.clone()))),
        Value::Number(text, long) => {
            refuse(*long, "literal with L suffix")?;
            number(text)
        }
        Value::DollarQuotedString(..)
        | Value::TripleSingleQuotedString(..)
        | Value::TripleDoubleQuotedString(..)
        | Value::EscapedStringLiteral(..)
        | Value::UnicodeStringLiteral(..)
        | Value::SingleQuotedByteStringLiteral(..)
        | Value::DoubleQuotedByteStringLiteral(..)
        | Value::TripleSingleQuotedByteStringLiteral(..)
        | Value::TripleDoubleQuotedByteStringLiteral(..)
        | Value::SingleQuotedRawStringLiteral(..)
        | Value::DoubleQuotedRawStringLiteral(..)
        | Value::TripleSingleQuotedRawStringLiteral(..)
        | Value::TripleDoubleQuotedRawStringLiteral(..)
        | Value::NationalStringLiteral(..)
        | Value::QuoteDelimitedStringLiteral(..)
        | Value::NationalQuoteDelimitedStringLiteral(..)
        | Value::HexStringLiteral(..)
        | Value::DoubleQuotedString(..)
        | Value::Placeholder(..) => unsupported(format!("literal {}", variant_name(value))),
    }
}

/// A numeric literal: an exact `int4` if it is all digits and fits in signed 32-bit, an `int`
/// (`int8`) if it fits in signed 64-bit, else a real carrying its text (PostgreSQL manual
/// §4.1.2.6).
fn number(text: &str) -> Result<RawExpr> {
    if text.bytes().all(|b| b.is_ascii_digit()) {
        if let Ok(n) = text.parse::<i32>() {
            Ok(RawExpr::Lit(Literal::Int4(n)))
        } else if let Ok(n) = text.parse::<i64>() {
            Ok(RawExpr::Lit(Literal::Int(n)))
        } else {
            unsupported("integer literal out of range")
        }
    } else {
        Ok(RawExpr::Lit(Literal::Real(text.to_owned())))
    }
}

/// The literal value of `e` if it is an unsigned integer literal, possibly in parentheses.
fn unsigned_integer(e: &Expr) -> Option<u64> {
    if let Expr::Nested(inner) = e {
        unsigned_integer(inner)
    } else if let Expr::Value(v) = e
        && let Value::Number(text, false) = &v.value
        && text.bytes().all(|b| b.is_ascii_digit())
    {
        text.parse().ok()
    } else {
        None
    }
}

/// The value of `e` if PostgreSQL's parser reads it as an integer constant: an unsigned integer
/// literal under any number of parentheses and unary minus signs. PostgreSQL's grammar folds a
/// minus sign applied to a numeric constant into the constant (`doNegate` in `gram.y`), so
/// `-1` and `-(1)` are the constant -1, while a unary plus stays an operator.
pub(crate) fn integer_constant(e: &Expr) -> Option<i128> {
    if let Expr::Nested(inner) = e {
        integer_constant(inner)
    } else if let Expr::UnaryOp {
        op: UnaryOperator::Minus,
        expr: inner,
    } = e
    {
        integer_constant(inner).map(|n| -n)
    } else {
        unsigned_integer(e).map(i128::from)
    }
}

/// Whether `e` is a numeric literal under any number of parentheses and unary minus signs.
/// PostgreSQL folds unary minus into any numeric constant (`doNegate` in `gram.y`), whereas
/// unary plus stays an operator.
fn is_numeric_constant(e: &Expr) -> bool {
    if let Expr::Nested(inner) = e {
        is_numeric_constant(inner)
    } else if let Expr::UnaryOp {
        op: UnaryOperator::Minus,
        expr: inner,
    } = e
    {
        is_numeric_constant(inner)
    } else {
        matches!(e, Expr::Value(v) if matches!(&v.value, Value::Number(_, false)))
    }
}

/// Whether `e` is a non-integer constant as PostgreSQL reads one in `ORDER BY`: `NULL`, a boolean
/// or string literal, or a non-integer numeric constant (including negated floats), possibly
/// parenthesized. PostgreSQL rejects every such constant (`"non-integer constant in ORDER BY"`),
/// whereas unary plus (`+1`) and operator expressions (`1 + 1`, `NOT TRUE`) stay sort keys.
pub(crate) fn is_non_integer_constant(e: &Expr) -> bool {
    if integer_constant(e).is_some() {
        false
    } else if is_numeric_constant(e) {
        true
    } else if let Expr::Nested(inner) = e {
        is_non_integer_constant(inner)
    } else if let Expr::Value(v) = e {
        matches!(
            &v.value,
            Value::Null | Value::Boolean(_) | Value::SingleQuotedString(_)
        )
    } else {
        false
    }
}

/// The text of `e` if it is a string literal, possibly in parentheses: a constant PostgreSQL
/// types by the column it is stored in.
pub(crate) fn string_literal(e: &Expr) -> Option<&str> {
    if let Expr::Nested(inner) = e {
        string_literal(inner)
    } else if let Expr::Value(v) = e
        && let Value::SingleQuotedString(text) = &v.value
    {
        Some(text)
    } else {
        None
    }
}

/// What a binary operator of SQL becomes.
#[derive(Clone, Copy)]
enum Binary {
    Op(Operator),
    Eq,
    And,
    Or,
}

impl Binary {
    /// Whether the operator is a comparison (`=`, `<>`, `<`, `<=`, `>`, `>=`).
    fn is_comparison(self) -> bool {
        match self {
            Binary::Eq
            | Binary::Op(
                Operator::Lt | Operator::Le | Operator::Gt | Operator::Ge | Operator::Ne,
            ) => true,
            Binary::And
            | Binary::Or
            | Binary::Op(
                Operator::Pos
                | Operator::Neg
                | Operator::Add
                | Operator::Sub
                | Operator::Mul
                | Operator::Div
                | Operator::Mod
                | Operator::Concat
                | Operator::In,
            ) => false,
        }
    }

    /// The operator applied to its operands, which it takes by value.
    fn apply(self, a: RawExpr, b: RawExpr) -> RawExpr {
        match self {
            Binary::Op(name) => RawExpr::op(name, vec![a, b]),
            Binary::Eq => RawExpr::Eq(Box::new(a), Box::new(b)),
            Binary::And => RawExpr::And(Box::new(a), Box::new(b)),
            Binary::Or => RawExpr::Or(Box::new(a), Box::new(b)),
        }
    }
}

/// Whether `e` is a comparison written without parentheses around it.
fn is_comparison(e: &Expr) -> bool {
    if let Expr::BinaryOp { op, .. } = e {
        binary(op).is_ok_and(Binary::is_comparison)
    } else {
        false
    }
}

fn binary(op: &BinaryOperator) -> Result<Binary> {
    match op {
        BinaryOperator::Plus => Ok(Binary::Op(Operator::Add)),
        BinaryOperator::Minus => Ok(Binary::Op(Operator::Sub)),
        BinaryOperator::Multiply => Ok(Binary::Op(Operator::Mul)),
        BinaryOperator::Divide => Ok(Binary::Op(Operator::Div)),
        BinaryOperator::Modulo => Ok(Binary::Op(Operator::Mod)),
        BinaryOperator::StringConcat => Ok(Binary::Op(Operator::Concat)),
        BinaryOperator::Lt => Ok(Binary::Op(Operator::Lt)),
        BinaryOperator::LtEq => Ok(Binary::Op(Operator::Le)),
        BinaryOperator::Gt => Ok(Binary::Op(Operator::Gt)),
        BinaryOperator::GtEq => Ok(Binary::Op(Operator::Ge)),
        BinaryOperator::NotEq => Ok(Binary::Op(Operator::Ne)),
        BinaryOperator::Eq => Ok(Binary::Eq),
        BinaryOperator::And => Ok(Binary::And),
        BinaryOperator::Or => Ok(Binary::Or),
        BinaryOperator::Spaceship
        | BinaryOperator::Xor
        | BinaryOperator::BitwiseOr
        | BinaryOperator::BitwiseAnd
        | BinaryOperator::BitwiseXor
        | BinaryOperator::DuckIntegerDivide
        | BinaryOperator::MyIntegerDivide
        | BinaryOperator::Match
        | BinaryOperator::Regexp
        | BinaryOperator::Glob
        | BinaryOperator::Custom(..)
        | BinaryOperator::PGBitwiseXor
        | BinaryOperator::PGBitwiseShiftLeft
        | BinaryOperator::PGBitwiseShiftRight
        | BinaryOperator::PGExp
        | BinaryOperator::PGOverlap
        | BinaryOperator::PGRegexMatch
        | BinaryOperator::PGRegexIMatch
        | BinaryOperator::PGRegexNotMatch
        | BinaryOperator::PGRegexNotIMatch
        | BinaryOperator::PGLikeMatch
        | BinaryOperator::PGILikeMatch
        | BinaryOperator::PGNotLikeMatch
        | BinaryOperator::PGNotILikeMatch
        | BinaryOperator::PGStartsWith
        | BinaryOperator::Arrow
        | BinaryOperator::LongArrow
        | BinaryOperator::HashArrow
        | BinaryOperator::HashLongArrow
        | BinaryOperator::AtAt
        | BinaryOperator::AtArrow
        | BinaryOperator::ArrowAt
        | BinaryOperator::HashMinus
        | BinaryOperator::AtQuestion
        | BinaryOperator::Question
        | BinaryOperator::QuestionAnd
        | BinaryOperator::QuestionPipe
        | BinaryOperator::PGCustomBinaryOperator(..)
        | BinaryOperator::Overlaps
        | BinaryOperator::DoubleHash
        | BinaryOperator::LtDashGt
        | BinaryOperator::AndLt
        | BinaryOperator::AndGt
        | BinaryOperator::LtLtPipe
        | BinaryOperator::PipeGtGt
        | BinaryOperator::AndLtPipe
        | BinaryOperator::PipeAndGt
        | BinaryOperator::LtCaret
        | BinaryOperator::GtCaret
        | BinaryOperator::QuestionHash
        | BinaryOperator::QuestionDash
        | BinaryOperator::QuestionDashPipe
        | BinaryOperator::QuestionDoublePipe
        | BinaryOperator::At
        | BinaryOperator::TildeEq
        | BinaryOperator::Assignment
        | BinaryOperator::Is
        | BinaryOperator::IsNot => unsupported(format!("binary operator {}", variant_name(op))),
    }
}

/// `CASE` as nested `ite`, innermost last; a missing `ELSE` is `NULL`. The simple form
/// `CASE x WHEN v THEN r` compares with `x = v` (ISO 9075-2, 6.12).
fn case(
    scope: &Scope,
    operand: Option<&Expr>,
    conditions: &[CaseWhen],
    else_result: Option<&Expr>,
) -> Result<RawExpr> {
    let operand = operand.map(|o| expr(scope, o)).transpose()?;
    let mut acc = match else_result {
        Some(e) => expr(scope, e)?,
        None => RawExpr::Null(()),
    };
    for when in conditions.iter().rev() {
        let test = expr(scope, &when.condition)?;
        let test = match &operand {
            Some(o) => RawExpr::Eq(Box::new(o.clone()), Box::new(test)),
            None => test,
        };
        acc = RawExpr::Ite(
            Box::new(test),
            Box::new(expr(scope, &when.result)?),
            Box::new(acc),
        );
    }
    Ok(acc)
}

/// Whether a call of `name` with `arity` arguments is an aggregate (M2).
fn is_aggregate(name: &str, arity: usize) -> bool {
    match name {
        "count" | "sum" | "avg" | "total" | "group_concat" | "string_agg" => true,
        // With several arguments `min` and `max` are scalar functions in some engines.
        "min" | "max" => arity == 1,
        _ => false,
    }
}

fn function(scope: &Scope, f: &Function) -> Result<RawExpr> {
    let Function {
        name,
        uses_odbc_syntax,
        parameters,
        args,
        within_group,
        filter,
        null_treatment,
        over,
    } = f;
    refuse(over.is_some(), "window function")?;
    let name = match name.0.as_slice() {
        [ObjectNamePart::Identifier(ident)] => ident_name(ident),
        _ => return unsupported("qualified function name"),
    };
    let list = match args {
        FunctionArguments::List(list) => list,
        FunctionArguments::None => return unsupported("function without argument list"),
        FunctionArguments::Subquery(_) => return unsupported("subquery"),
    };
    if is_aggregate(&name, list.args.len()) {
        return unsupported("aggregate");
    }
    refuse(*uses_odbc_syntax, "function ODBC syntax")?;
    refuse(
        !matches!(parameters, FunctionArguments::None),
        "function parameters",
    )?;
    refuse(!within_group.is_empty(), "function WITHIN GROUP")?;
    refuse(filter.is_some(), "function FILTER")?;
    refuse(null_treatment.is_some(), "function null treatment")?;
    match list.duplicate_treatment {
        None => {}
        Some(DuplicateTreatment::All | DuplicateTreatment::Distinct) => {
            return unsupported("function argument quantifier");
        }
    }
    refuse(!list.clauses.is_empty(), "function argument clause")?;
    let mut raw = Vec::with_capacity(list.args.len());
    for arg in &list.args {
        match arg {
            FunctionArg::Unnamed(FunctionArgExpr::Expr(e)) => raw.push(expr(scope, e)?),
            FunctionArg::Unnamed(
                FunctionArgExpr::Wildcard
                | FunctionArgExpr::QualifiedWildcard(_)
                | FunctionArgExpr::WildcardWithOptions(_),
            ) => return unsupported("function argument *"),
            FunctionArg::Named { .. } | FunctionArg::ExprNamed { .. } => {
                return unsupported("named function argument");
            }
        }
    }
    match name.as_str() {
        "coalesce" => coalesce(raw),
        "nullif" => match <[RawExpr; 2]>::try_from(raw) {
            // `NULLIF(a, b)` is `CASE WHEN a = b THEN NULL ELSE a END` (ISO 9075-2, 6.12).
            Ok([a, b]) => Ok(RawExpr::Ite(
                Box::new(RawExpr::Eq(Box::new(a.clone()), Box::new(b))),
                Box::new(RawExpr::Null(())),
                Box::new(a),
            )),
            Err(raw) => unsupported(format!("function nullif/{}", raw.len())),
        },
        // Any other function goes to the runner by name, which never resolves it to an
        // operator.
        _ => Ok(RawExpr::Call {
            func: name,
            args: raw,
        }),
    }
}

/// `COALESCE(a, b, c, ...)` as `coalesce(a, coalesce(b, ...))` (ISO 9075-2, 6.12).
fn coalesce(args: Vec<RawExpr>) -> Result<RawExpr> {
    let arity = args.len();
    let mut rev = args.into_iter().rev();
    match (rev.next(), arity) {
        (Some(last), 2..) => {
            Ok(rev.fold(last, |acc, a| RawExpr::Coalesce(Box::new(a), Box::new(acc))))
        }
        _ => unsupported(format!("function coalesce/{arity}")),
    }
}
