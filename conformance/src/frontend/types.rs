//! SQL type names to the canonical type names of the wire protocol.

use sqlparser::ast::{CharLengthUnits, CharacterLength, DataType, ExactNumberInfo, TimezoneInfo};

use super::{CharLimit, Result, fail, unsupported};

/// PostgreSQL's maximum `CHAR(n)` length (`MaxAttrSize`, 10 MiB).
const MAX_CHAR_LENGTH: u64 = 10_485_760;

/// Maximum `NUMERIC(p, s)` precision supported by PostgreSQL (`NUMERIC_MAX_PRECISION`).
const MAX_NUMERIC_PRECISION: u64 = 1000;

/// A resolved SQL column/cast type together with any length or precision/scale modifier.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct ColumnType {
    pub(crate) ty: TypeName,
    pub(crate) char_limit: Option<CharLimit>,
    pub(crate) numeric_mod: Option<(u64, u64)>,
}

impl ColumnType {
    const fn plain(ty: TypeName) -> Self {
        Self {
            ty,
            char_limit: None,
            numeric_mod: None,
        }
    }
}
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
/// Floating-point names: explicit `FLOAT4` maps to `float4` (32-bit IEEE-754 binary32,
/// M5.12), while `REAL`, `FLOAT`, `DOUBLE PRECISION`, and `FLOAT8` map to `real` (64-bit
/// IEEE-754 binary64 / `float8`, keeping `REAL` as `float8` for `sqllogictest` compatibility;
/// see `SPEC.md` §5).
#[expect(
    clippy::too_many_lines,
    reason = "the exhaustive list of unsupported variants"
)]
pub(crate) fn column_type(ty: &DataType) -> Result<ColumnType> {
    match ty {
        DataType::SmallInt(None) | DataType::Int2(None) => Ok(ColumnType::plain(TypeName::Int2)),
        DataType::Int(None) | DataType::Integer(None) | DataType::Int4(None) => {
            Ok(ColumnType::plain(TypeName::Int4))
        }
        DataType::BigInt(None) | DataType::Int8(None) => Ok(ColumnType::plain(TypeName::Int)),
        DataType::SmallInt(Some(_))
        | DataType::Int2(Some(_))
        | DataType::Int(Some(_))
        | DataType::Integer(Some(_))
        | DataType::Int4(Some(_))
        | DataType::BigInt(Some(_))
        | DataType::Int8(Some(_)) => unsupported("type with display width"),
        DataType::Text => Ok(ColumnType::plain(TypeName::Text)),
        DataType::Varchar(length)
        | DataType::CharacterVarying(length)
        | DataType::CharVarying(length) => Ok(ColumnType {
            ty: TypeName::Text,
            char_limit: varchar_limit(length.as_ref())?.map(CharLimit::Varchar),
            numeric_mod: None,
        }),
        DataType::Char(length) | DataType::Character(length) => Ok(ColumnType {
            ty: TypeName::Bpchar,
            char_limit: Some(CharLimit::Bpchar(char_limit(length.as_ref())?)),
            numeric_mod: None,
        }),
        DataType::Bool | DataType::Boolean => Ok(ColumnType::plain(TypeName::Bool)),
        DataType::Numeric(info) | DataType::Decimal(info) | DataType::Dec(info) => match info {
            ExactNumberInfo::None => Ok(ColumnType::plain(TypeName::Numeric)),
            ExactNumberInfo::Precision(p) => numeric_column_type(*p, 0),
            ExactNumberInfo::PrecisionAndScale(p, scale) => {
                let Ok(s) = u64::try_from(*scale) else {
                    return unsupported("numeric with negative scale");
                };
                numeric_column_type(*p, s)
            }
        },
        DataType::Float4 => Ok(ColumnType::plain(TypeName::Float4)),
        DataType::Float(ExactNumberInfo::None)
        | DataType::Real
        | DataType::Double(ExactNumberInfo::None)
        | DataType::DoublePrecision
        | DataType::Float8 => Ok(ColumnType::plain(TypeName::Real)),
        DataType::Float(
            ExactNumberInfo::Precision(_) | ExactNumberInfo::PrecisionAndScale(_, _),
        )
        | DataType::Double(
            ExactNumberInfo::Precision(_) | ExactNumberInfo::PrecisionAndScale(_, _),
        ) => unsupported("float with precision"),
        DataType::Date => Ok(ColumnType::plain(TypeName::Date)),
        DataType::Time(None, TimezoneInfo::None | TimezoneInfo::WithoutTimeZone) => {
            Ok(ColumnType::plain(TypeName::Time))
        }
        DataType::Time(Some(_), TimezoneInfo::None | TimezoneInfo::WithoutTimeZone) => {
            unsupported("time with precision")
        }
        DataType::Time(_, TimezoneInfo::WithTimeZone | TimezoneInfo::Tz) => {
            unsupported("type Time with time zone")
        }
        DataType::Timestamp(None, TimezoneInfo::None | TimezoneInfo::WithoutTimeZone) => {
            Ok(ColumnType::plain(TypeName::Timestamp))
        }
        DataType::Timestamp(Some(_), TimezoneInfo::None | TimezoneInfo::WithoutTimeZone) => {
            unsupported("timestamp with precision")
        }
        DataType::Timestamp(None, TimezoneInfo::WithTimeZone | TimezoneInfo::Tz) => {
            Ok(ColumnType::plain(TypeName::Timestamptz))
        }
        DataType::Timestamp(Some(_), TimezoneInfo::WithTimeZone | TimezoneInfo::Tz) => {
            unsupported("timestamptz with precision")
        }
        DataType::Interval {
            fields: None,
            precision: None,
        } => Ok(ColumnType::plain(TypeName::Interval)),
        DataType::Interval { .. } => unsupported("interval with qualifier or precision"),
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
        | DataType::Int2Unsigned(..)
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
/// some limit; lengths of 0 or above PostgreSQL's `MaxAttrSize` (`10_485_760`) fail.
fn varchar_limit(length: Option<&CharacterLength>) -> Result<Option<u64>> {
    match length {
        None => Ok(None),
        Some(CharacterLength::IntegerLength {
            length,
            unit: None | Some(CharLengthUnits::Characters),
        }) => {
            if *length == 0 {
                return fail("length for type varchar must be at least 1");
            }
            if *length > MAX_CHAR_LENGTH {
                return fail(format!(
                    "length for type varchar cannot exceed {MAX_CHAR_LENGTH}"
                ));
            }
            Ok(Some(*length))
        }
        Some(CharacterLength::IntegerLength {
            unit: Some(CharLengthUnits::Octets),
            ..
        }) => unsupported("varchar length in octets"),
        Some(CharacterLength::Max) => unsupported("varchar(max)"),
    }
}

/// Validate `NUMERIC(p, s)` precision and scale.
fn numeric_column_type(p: u64, s: u64) -> Result<ColumnType> {
    if p == 0 {
        return fail("NUMERIC precision must be at least 1");
    }
    if p > MAX_NUMERIC_PRECISION {
        return fail("NUMERIC precision must be at most 1000");
    }
    if s > p {
        return unsupported("numeric with scale greater than precision");
    }
    Ok(ColumnType {
        ty: TypeName::Numeric,
        char_limit: None,
        numeric_mod: Some((p, s)),
    })
}

/// The width of `CHAR(n)` / `CHARACTER(n)`, in characters as PostgreSQL counts it; defaults to 1
/// when `(n)` is omitted (PostgreSQL manual §8.3). Octet lengths and `MAX` are refused, and
/// lengths of 0 or above PostgreSQL's `MaxAttrSize` (`10_485_760`) fail.
fn char_limit(length: Option<&CharacterLength>) -> Result<u64> {
    match length {
        None => Ok(1),
        Some(CharacterLength::IntegerLength {
            length,
            unit: None | Some(CharLengthUnits::Characters),
        }) => {
            if *length == 0 {
                return fail("length for type char must be at least 1");
            }
            if *length > MAX_CHAR_LENGTH {
                return fail(format!(
                    "length for type char cannot exceed {MAX_CHAR_LENGTH}"
                ));
            }
            Ok(*length)
        }
        Some(CharacterLength::IntegerLength {
            unit: Some(CharLengthUnits::Octets),
            ..
        }) => unsupported("char length in octets"),
        Some(CharacterLength::Max) => unsupported("char(max)"),
    }
}
