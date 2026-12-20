use std::path::PathBuf;

/// Errors returned by [`crate::Client`].
#[derive(Debug, thiserror::Error)]
pub enum ClientError {
    /// Failed to spawn the `sqlemma-api` subprocess.
    #[error("failed to spawn sqlemma-api at `{path}`: {source}")]
    Spawn {
        /// Path to the `sqlemma-api` binary.
        path: PathBuf,
        /// Underlying OS error.
        #[source]
        source: std::io::Error,
    },

    /// I/O failure communicating with the `sqlemma-api` subprocess.
    #[error("I/O error communicating with sqlemma-api: {0}")]
    Io(#[from] std::io::Error),

    /// The server reported a protocol version incompatible with this client.
    #[error("sqlemma-api protocol version mismatch: expected {expected}, got {got}")]
    ProtocolVersionMismatch {
        /// Protocol version expected by this client.
        expected: u64,
        /// Protocol version reported by the server.
        got: u64,
    },

    /// The server reported a dialect other than the one required by the caller.
    #[error("sqlemma-api dialect mismatch: expected `{expected}`, got `{got}`")]
    DialectMismatch {
        /// Dialect expected by the client or adapter.
        expected: String,
        /// Dialect reported by the server.
        got: String,
    },

    /// Failed to serialize a request or deserialize a response as JSON.
    #[error("JSON codec error: {0}")]
    Json(#[from] serde_json::Error),

    /// The `sqlemma-api` server returned a structured error response.
    #[error("sqlemma-api error: {0}")]
    ApiError(String),

    /// The server returned a well-formed response variant other than the one expected.
    #[error("unexpected sqlemma-api response: expected `{expected}`, got `{got}`")]
    UnexpectedResponse {
        /// Expected response variant name.
        expected: &'static str,
        /// Actual response variant name received.
        got: String,
    },
}
