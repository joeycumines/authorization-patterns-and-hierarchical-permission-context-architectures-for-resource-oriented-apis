//! Generates the messages and the clients of the API from the descriptors that
//! Buf has built. Nothing here needs `protoc` or a network.

use prost::Message;
use std::error::Error;

fn main() -> Result<(), Box<dyn Error>> {
    println!("cargo:rerun-if-changed=api.pb");
    let descriptors = std::fs::read("api.pb").map_err(|error| {
        format!("examples/rust-server/api.pb: {error}. `gmake examples.generate` makes it.")
    })?;
    // The service handles requests before they are decoded (src/grpc.rs), so
    // it has no use for generated servers. The clients are for its tests.
    tonic_prost_build::configure()
        .build_server(false)
        .btree_map(".")
        .compile_fds(prost_types::FileDescriptorSet::decode(&*descriptors)?)?;
    Ok(())
}
