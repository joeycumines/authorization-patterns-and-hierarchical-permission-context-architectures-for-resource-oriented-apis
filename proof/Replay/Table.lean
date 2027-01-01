import Replay.Derive

/-! The types with private state. Every other public type is written in full. -/
namespace Replay.Table

open authz in
replay_bridge
  view descriptor.Permission [key, resource_type, operation, «class», is_explicit_grant_only]
  view descriptor.Binding [target, patterns, is_per_item, wildcard_variables]
  view descriptor.Requirement [permission, binding, condition]
  view descriptor.WriteField [name, child, is_collection, is_writable, oneof, guard]
  view descriptor.Address [operation, resource_type, binding]
  view descriptor.Batch [items_field, parent, hoisted_fields, partial_success]
  view descriptor.Method [rpc, input_type, disposition, effect, requirements, address, batch,
    item_filter, is_server_streaming, writable_fields]
  view descriptor.Resource [resource_type, plural, patterns]
  view descriptor.Key [permission, patterns]
  slot descriptor.Catalog
  slot freshness.Source
  view policy.Alert [kind, key, scope]
  view policy.Evaluation [scope, predicate, effect, keys]
  slot policy.Facts
  both policy.Grant [scope, effect, selection]
  view request.Check [permission, target, address, supplied, reported_key, is_indirect]
  view request.WriteSelection [item, body, populated, masks, upsert, replaces, fields]
  view request.Plan [checks, target, writes, item_count, validate_only, allow_missing, batch_mask]
  slot request.gateway.Gateway
  slot store.Store
  both server.Status [code, message, reason, domain, permission, resource, alerts, failed_requests]
  slot server.Caller
  slot server.Server
  view server.Pin [alerts, revision]
  both server.QueryOutput [response, alerts]
  both server.cache.SharedProof [key, expires]
  both server.point.Demand [target, predicates, evaluations]
  both server.point.PointRead [demand, revision]
  both server.point.ReadCheck [demand, revision]
  both server.named.ReportSpelling [as_str]
  view server.named.NamedCall []
  both server.flow.Pending [obligation, revision, subject_context, alerts, plan, selected_parents,
    predicates, batch_failures]
  both server.flow.Ready [effects, failed_requests, alerts, plan, selected, list_parent]
  slot client.Client
  slot client.Ticket
  view client.Advice []
  view client.RootSnapshot [accepted, refresh, discarded_contexts, descriptor_etag, advice]
  view client.Coverage [key, regions]
  view client.UsableMethod [rpc, requirements]

end Replay.Table
