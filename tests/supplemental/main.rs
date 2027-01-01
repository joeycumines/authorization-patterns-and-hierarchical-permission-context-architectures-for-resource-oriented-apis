//! Supplemental implementation tests.
//!
//! Expected outcomes come from the v1.8 contracts, not the current Rust
//! implementation. See `tests/supplemental/README.md`.

mod aliases;
mod archetypes;
mod batch;
mod cache;
mod conformance;
mod context_client;
mod corpus;
mod definitions;
mod descriptors;
mod diagnostics;
mod disclosure;
mod gateway;
mod hidden;
mod interactions;
mod manifest;
mod missing;
mod named;
mod names;
mod phases;
mod policy_store;
mod properties;
mod protocol;
mod rejections;
mod releases;
mod replay;
mod server;
mod shapes;
mod status;
mod support;
mod trace;
mod versions;
mod wire;

#[test]
fn synthetic_descriptor_builder_round_trips_public_interpretation() {
    let catalog = support::catalog(&support::desc::base_api(), "etag.v1.WidgetService");
    assert_eq!(catalog.methods().len(), 1);
    assert_eq!(catalog.keys().len(), 1);
    assert_eq!(
        catalog.keys()[0].permission().key().as_bytes(),
        b"widgets.get"
    );
}
