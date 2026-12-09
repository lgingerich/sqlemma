//! SQL type names to the canonical type names of the wire protocol.

use sqlparser::ast::{CharLengthUnits, CharacterLength, DataType, ExactNumberInfo, TimezoneInfo};

use super::{CharLimit, Result, unsupported};
use crate::raw::TypeName;
use crate::util::variant_name;

/// The canonical type of a column declared with `ty`, and its character length constraint if it
/// is a `VARCHAR(n)` or `CHAR(n)`.
///
/// `INTEGER`, `INT`, and `INT4` without a display width are `int4` (PostgreSQL's 32-bit signed
/// integer); `BIGINT` and `INT8` without a display width are `int` (PostgreSQL's 64-bit signed
/// integer `int8`).
///
/// `VARCHAR(n)` (and its synonyms) is `text` with the limit `n` kept by the catalog. PostgreSQL
/// rejects a longer value, except that it truncates one whose excess characters are all spaces
/// (PostgreSQL manual §8.3, Character Types), so `INSERT ... VALUES ('abc   ')` into a
/// `VARCHAR(3)` stores `abc`; neither is modelled, and an `INSERT` of a string literal longer
/// than `n` into the column is `unsupported` (`statement.rs`). A value computed by an expression
/// or by `INSERT ... SELECT` is not length-checked: an over-length computed value is stored
/// whole where PostgreSQL rejects or truncates it.
///
/// `CHAR(n)` and `CHARACTER(n)` (defaulting to `n = 1` when `(n)` is omitted, per SQL standard
/// and PostgreSQL manual §8.3) map to `bpchar`. `INSERT ... VALUES` string literals are padded
/// with trailing ASCII spaces to `n` (or trailing spaces truncated); non-space characters beyond
/// `n` are `unsupported` (`statement.rs`). Computed values and `INSERT ... SELECT` are not
/// padded or length-checked.
///
/// Floating-point names (`REAL`, `FLOAT4`, `FLOAT`, `DOUBLE PRECISION`, `FLOAT8`) are mapped to
/// `real` (modelled as IEEE-754 binary64 / `float8` in `Postgres`, a deliberate M2
/// simplification for `REAL`/`FLOAT4`; see `SPEC.md` §5).
#[expect(
    clippy::too_many_lines,
    reason = "the exhaustive list of unsupported variants"
)]
pub(crate) fn column_type(ty: &DataType) -> Result<(TypeName, Option<CharLimit>)> {
    match ty {
        DataType::Int(None) | DataType::Integer(None) | DataType::Int4(None) => {
            Ok((TypeName::Int4, None))
        }
        DataType::BigInt(None) | DataType::Int8(None) => Ok((TypeName::Int, None)),
        DataType::Int(Some(_))
        | DataType::Integer(Some(_))
        | DataType::Int4(Some(_))
        | DataType::BigInt(Some(_))
        | DataType::Int8(Some(_)) => unsupported("type with display width"),
        DataType::Text => Ok((TypeName::Text, None)),
        DataType::Varchar(length)
        | DataType::CharacterVarying(length)
        | DataType::CharVarying(length) => Ok((
            TypeName::Text,
            varchar_limit(length.as_ref())?.map(CharLimit::Varchar),
        )),
        DataType::Char(length) | DataType::Character(length) => Ok((
            TypeName::Bpchar,
            Some(CharLimit::Bpchar(char_limit(length.as_ref())?)),
        )),
        DataType::Bool | DataType::Boolean => Ok((TypeName::Bool, None)),
        DataType::Numeric(info) | DataType::Decimal(info) | DataType::Dec(info) => match info {
            ExactNumberInfo::None | ExactNumberInfo::Precision(_) => Ok((TypeName::Numeric, None)),
            ExactNumberInfo::PrecisionAndScale(_, scale) if *scale >= 0 => {
                Ok((TypeName::Numeric, None))
            }
            ExactNumberInfo::PrecisionAndScale(_, _) => unsupported("numeric with negative scale"),
        },
        DataType::Float(_)
        | DataType::Real
        | DataType::Double(_)
        | DataType::DoublePrecision
        | DataType::Float4
        | DataType::Float8 => Ok((TypeName::Real, None)),
        DataType::Date => Ok((TypeName::Date, None)),
        DataType::Timestamp(_, TimezoneInfo::None | TimezoneInfo::WithoutTimeZone) => {
            Ok((TypeName::Timestamp, None))
        }
        DataType::Timestamp(_, TimezoneInfo::WithTimeZone | TimezoneInfo::Tz) => {
            unsupported("type Timestamp with time zone")
        }
        DataType::Interval { .. } => Ok((TypeName::Interval, None)),
        DataType::Table(..)
        | DataType::NamedTable { .. }
        | DataType::Nvarchar(..)
        | DataType::Uuid
        | DataType::CharacterLargeObject(..)
        | DataType::CharLargeObject(..)
        | DataType::Clob(..)
        | DataType::Binary(..)
        | DataType::Varbinary(..)
        | DataType::Blob(..)
        | DataType::TinyBlob
        | DataType::MediumBlob
        | DataType::LongBlob
        | DataType::Bytes(..)
        | DataType::DecimalUnsigned(..)
        | DataType::BigNumeric(..)
        | DataType::BigDecimal(..)
        | DataType::DecUnsigned(..)
        | DataType::FloatUnsigned(..)
        | DataType::TinyInt(..)
        | DataType::TinyIntUnsigned(..)
        | DataType::UTinyInt
        | DataType::Int2(..)
        | DataType::Int2Unsigned(..)
        | DataType::SmallInt(..)
        | DataType::SmallIntUnsigned(..)
        | DataType::USmallInt
        | DataType::MediumInt(..)
        | DataType::MediumIntUnsigned(..)
        | DataType::Int16
        | DataType::Int32
        | DataType::Int64
        | DataType::Int128
        | DataType::Int256
        | DataType::IntUnsigned(..)
        | DataType::Int4Unsigned(..)
        | DataType::IntegerUnsigned(..)
        | DataType::HugeInt
        | DataType::UHugeInt
        | DataType::UInt8
        | DataType::UInt16
        | DataType::UInt32
        | DataType::UInt64
        | DataType::UInt128
        | DataType::UInt256
        | DataType::BigIntUnsigned(..)
        | DataType::UBigInt
        | DataType::Int8Unsigned(..)
        | DataType::Signed
        | DataType::SignedInteger
        | DataType::Unsigned
        | DataType::UnsignedInteger
        | DataType::Float32
        | DataType::Float64
        | DataType::RealUnsigned
        | DataType::DoubleUnsigned(..)
        | DataType::DoublePrecisionUnsigned
        | DataType::Zerofill(..)
        | DataType::Date32
        | DataType::Time(..)
        | DataType::Datetime(..)
        | DataType::Datetime64(..)
        | DataType::TimestampNtz(..)
        | DataType::JSON
        | DataType::JSONB
        | DataType::Regclass
        | DataType::TinyText
        | DataType::MediumText
        | DataType::LongText
        | DataType::String(..)
        | DataType::Collate(..)
        | DataType::FixedString(..)
        | DataType::Bytea
        | DataType::Bit(..)
        | DataType::BitVarying(..)
        | DataType::VarBit(..)
        | DataType::Custom(..)
        | DataType::Array(..)
        | DataType::Map(..)
        | DataType::Tuple(..)
        | DataType::Nested(..)
        | DataType::Object(..)
        | DataType::Enum(..)
        | DataType::Set(..)
        | DataType::Struct(..)
        | DataType::Union(..)
        | DataType::Nullable(..)
        | DataType::LowCardinality(..)
        | DataType::Unspecified
        | DataType::Trigger
        | DataType::AnyType
        | DataType::GeometricType(..)
        | DataType::TsVector
        | DataType::TsQuery => unsupported(format!("type {}", variant_name(ty))),
    }
}

/// The limit of `VARCHAR(n)`, in characters as PostgreSQL counts it; none without `(n)`. The
/// forms PostgreSQL does not have (a length in octets, `MAX`) are refused rather than read as
/// some limit.
fn varchar_limit(length: Option<&CharacterLength>) -> Result<Option<u64>> {
    match length {
        None => Ok(None),
        Some(CharacterLength::IntegerLength {
            length,
            unit: None | Some(CharLengthUnits::Characters),
        }) => Ok(Some(*length)),
        Some(CharacterLength::IntegerLength {
            unit: Some(CharLengthUnits::Octets),
            ..
        }) => unsupported("varchar length in octets"),
        Some(CharacterLength::Max) => unsupported("varchar(max)"),
    }
}

/// The width of `CHAR(n)` / `CHARACTER(n)`, in characters as PostgreSQL counts it; defaults to 1
/// when `(n)` is omitted (PostgreSQL manual §8.3). Octet lengths and `MAX` are refused.
fn char_limit(length: Option<&CharacterLength>) -> Result<u64> {
    match length {
        None => Ok(1),
        Some(CharacterLength::IntegerLength {
            length,
            unit: None | Some(CharLengthUnits::Characters),
        }) => Ok(*length),
        Some(CharacterLength::IntegerLength {
            unit: Some(CharLengthUnits::Octets),
            ..
        }) => unsupported("char length in octets"),
        Some(CharacterLength::Max) => unsupported("char(max)"),
    }
}
