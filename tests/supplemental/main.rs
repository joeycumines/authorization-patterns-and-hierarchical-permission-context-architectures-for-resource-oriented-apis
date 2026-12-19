//! Supplemental implementation tests.
//!
//! The Rust library in `src/` is the executable specification and `proof/`
//! verifies its laws. This target is strictly additional, concrete
//! end-to-end testing for practical confidence. It is not normative and not
//! a conformance oracle: when this suite and the contracts disagree, the
//! Rust contract and its proof are the reference and the disagreement is a
//! finding to check. See `tests/supplemental/README.md`.

mod aliases;
mod archetypes;
mod batch;
mod context_client;
mod corpus;
mod descriptors;
mod gateway;
mod names;
mod policy_store;
mod properties;
mod rejections;
mod server;
mod support;
mod wire;

#[test]
fn synthetic_descriptor_builder_round_trips_public_interpretation() {
    let catalog = support::catalog(&support::desc::base_api(), "etag.v1.WidgetService");
    assert_eq!(catalog.methods().len(), 1);
    assert_eq!(catalog.keys().len(), 1);
    assert_eq!(catalog.keys()[0].permission.key.as_bytes(), b"widgets.get");
}
