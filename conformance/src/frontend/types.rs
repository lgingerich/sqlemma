//! SQL type names to the canonical type names of the wire protocol.

use sqlparser::ast::DataType;

use super::{Result, unsupported};
use crate::raw::TypeName;
use crate::util::variant_name;

/// The canonical type of a column declared with `ty`.
///
/// The integer names are taken as 64-bit integers only without a display width. A character
/// type with a length limit is `text`: the reference engines that enforce the limit reject a
/// longer value (SQLite ignores it), so an engine-independent record never stores one. `CHAR(n)`
/// pads, so it is not `text`. Every floating-point name is `real`; the runner decides whether
/// the dialect has it.
#[expect(
    clippy::too_many_lines,
    reason = "the exhaustive list of unsupported variants"
)]
pub(crate) fn column_type(ty: &DataType) -> Result<TypeName> {
    match ty {
        DataType::Int(None) | DataType::Integer(None) | DataType::BigInt(None) => Ok(TypeName::Int),
        DataType::Int(Some(_)) | DataType::Integer(Some(_)) | DataType::BigInt(Some(_)) => {
            unsupported("type with display width")
        }
        DataType::Text
        | DataType::Varchar(_)
        | DataType::CharacterVarying(_)
        | DataType::CharVarying(_) => Ok(TypeName::Text),
        DataType::Bool | DataType::Boolean => Ok(TypeName::Bool),
        DataType::Float(_)
        | DataType::Real
        | DataType::Double(_)
        | DataType::DoublePrecision
        | DataType::Float4
        | DataType::Float8 => Ok(TypeName::Real),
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
        | DataType::Int8(..)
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
