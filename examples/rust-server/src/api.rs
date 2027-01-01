//! The API as its descriptors declare it. They are compiled in, because the
//! handlers were compiled against them too.

use authz_tonic::Api;
use std::sync::LazyLock;

/// The generated messages, in the modules that they expect.
#[allow(
    clippy::doc_markdown,
    clippy::doc_lazy_continuation,
    clippy::large_enum_variant,
    clippy::pedantic
)]
pub mod proto {
    pub mod google {
        pub mod api {
            tonic::include_proto!("google.api");
        }
        pub mod longrunning {
            tonic::include_proto!("google.longrunning");
        }
        pub mod rpc {
            tonic::include_proto!("google.rpc");
        }
    }
    pub mod library {
        pub mod v1 {
            tonic::include_proto!("library.v1");
        }
        pub mod options {
            pub mod v1 {
                tonic::include_proto!("library.options.v1");
            }
        }
    }
    pub mod authz {
        pub mod v1 {
            tonic::include_proto!("authz.v1");
        }
    }
}

const DESCRIPTORS: &[u8] = include_bytes!("../api.pb");

/// Read once, when it is first needed.
pub static API: LazyLock<Api> = LazyLock::new(|| {
    Api::new(
        DESCRIPTORS,
        "library.v1.LibraryService",
        "library.options.v1",
    )
    .expect("the Buf plugin has checked the declarations")
});
