//! SQL type names to the canonical type names of the wire protocol.

use sqlparser::ast::{CharLengthUnits, CharacterLength, DataType};

use super::{Result, unsupported};
use crate::raw::TypeName;
use crate::util::variant_name;

/// The canonical type of a column declared with `ty`, and its length limit in characters if it
/// is a `VARCHAR(n)`.
///
/// `INTEGER`, `INT`, `BIGINT` and `INT8` without a display width are all `int`, the 64-bit
/// integer type of `Postgres`. For `BIGINT` and `INT8`, two names of one type, that is
/// PostgreSQL's `int8`. For `INTEGER` and `INT` it is a deliberate simplification (`SPEC.md`
/// §5), not an equivalence: PostgreSQL types them `int4` and raises SQLSTATE 22003 outside
/// ±2^31, so where its `int4` arithmetic overflows, `exec` returns the 64-bit result and a record
/// PostgreSQL rejects can pass. An `int4` type replaces this in M2; until then `INT4`, which
/// names the 32-bit type outright, is `unsupported` rather than a further case of it.
///
/// `VARCHAR(n)` (and its synonyms) is `text` with the limit `n` kept by the catalog. PostgreSQL
/// rejects a longer value, except that it truncates one whose excess characters are all spaces
/// (PostgreSQL manual §8.3, Character Types), so `INSERT ... VALUES ('abc   ')` into a
/// `VARCHAR(3)` stores `abc`; neither is modelled, and an `INSERT` of a string literal longer
/// than `n` into the column is `unsupported` (`statement.rs`). A value computed by an expression
/// or by `INSERT ... SELECT` is not length-checked: an over-length computed value is stored
/// whole where PostgreSQL rejects or truncates it. `CHAR(n)` pads, so it is not `text`. Every
/// floating-point name is `real`; the runner decides whether the dialect has it.
#[expect(
    clippy::too_many_lines,
    reason = "the exhaustive list of unsupported variants"
)]
pub(crate) fn column_type(ty: &DataType) -> Result<(TypeName, Option<u64>)> {
    match ty {
        DataType::Int(None)
        | DataType::Integer(None)
        | DataType::BigInt(None)
        | DataType::Int8(None) => Ok((TypeName::Int, None)),
        DataType::Int(Some(_))
        | DataType::Integer(Some(_))
        | DataType::BigInt(Some(_))
        | DataType::Int8(Some(_)) => unsupported("type with display width"),
        DataType::Text => Ok((TypeName::Text, None)),
        DataType::Varchar(length)
        | DataType::CharacterVarying(length)
        | DataType::CharVarying(length) => Ok((TypeName::Text, varchar_limit(length.as_ref())?)),
        DataType::Bool | DataType::Boolean => Ok((TypeName::Bool, None)),
        DataType::Float(_)
        | DataType::Real
        | DataType::Double(_)
        | DataType::DoublePrecision
        | DataType::Float4
        | DataType::Float8 => Ok((TypeName::Real, None)),
        DataType::Table(..)
        | DataType::NamedTable { .. }
        | DataType::Character(..)
        | DataType::Char(..)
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
        | DataType::Numeric(..)
        | DataType::Decimal(..)
        | DataType::DecimalUnsigned(..)
        | DataType::BigNumeric(..)
        | DataType::BigDecimal(..)
        | DataType::Dec(..)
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
        | DataType::Int4(..)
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
        | DataType::Date
        | DataType::Date32
        | DataType::Time(..)
        | DataType::Datetime(..)
        | DataType::Datetime64(..)
        | DataType::Timestamp(..)
        | DataType::TimestampNtz(..)
        | DataType::Interval { .. }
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
