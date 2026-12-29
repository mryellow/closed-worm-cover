//! The checker of docs/0002, for certificates in the form of docs/0003 §2. The mathematics is docs/0001.
#![forbid(unsafe_code)]

pub mod bound;
pub mod certificate;
pub mod number;
pub mod start;
pub mod tree;

/// Why a certificate is refused.
pub type Reason = &'static str;
