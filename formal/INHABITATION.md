# Inhabitation of theorem preconditions

Every theorem in the Lean development is conditional. This file records, for the theorems the formal manifest inventories as the semantic core, whether their combined preconditions are known to be satisfiable on a non-trivial instance.

Method: each theorem's signature is extracted from its source declaration and only its **premises** (the part before the final top-level colon) are classified; conclusions never decide a row. A `demo*` theorem in `Authz/Inhabitation.lean` that invokes a row is recorded as its witness; witnesses declared with top-level binders are marked *general* because they are ∀-quantified application schemes, not closed concrete instances. `Authz.Inhabitation.Witnessed` conjoins the principal predicates into one auditable certificate. A row marked *kernel-stuck* needs a primitive the kernel cannot reduce; `native_decide` discharges those propositions, which is how they are known to be true, but the repository's axiom audit forbids it. *Open* means a propositional premise with no witness and no established blocker; it does not assert the premise is unsatisfiable.

## Witnessed classes

Kernel-checked in `Authz/Inhabitation.lean`: `Descriptor.WellFormed` and `PolicyStore.admissible` (minimal descriptor and store), `ValidKeyDomains`, `Claim.WellFormed`, `contextValid`, `RootReply.complete`, `GroupedReply.CanonicalFields`, `ProducedState`, `Query.ValidMappings`, `PolicyStore.QueryAgreement`, `Facts.Extends`, `Authorization.complete`, `SelectionFloor`, `SerialsBounded`, `RootFresh`, `Nameable`, `DownwardMonotone`, concrete `pathOk`/`Pattern.matches`/`Domain.contains`, `offer = ALLOW`, `offer = DENY`, `RequestAllowed`, `RequestDenied`, `directGrants` acceptance, and the preconditions of `served_later`.

Executable `#guard` evidence (no kernel proof): the endpoint-scale `Descriptor.valid` and `PolicyStore.admissible`.

## Kernel boundaries

- `String.splitOnAux` is `@[irreducible]`; `String` is ByteArray-backed, so `toList`/`ofList` do not round-trip definitionally, though string equality does reduce on concrete strings. `splitOnString` (structural, fuel-bounded) now replaces `String.splitOn` in `MethodDecl.hoistedItemField?`.
- `List.mergeSort` is `@[irreducible]`, even on a singleton. Where a concrete list is pairwise sorted, `List.mergeSort_of_pairwise` still proves its sort result.
- `Except` has no `DecidableEq`. The derived `Json` codecs for lists are partial in the kernel: `toJson` and `fromJson?` reduce for `String` and `Nat` but not for `List`.
- The private monadic registration helpers (`reflectedType`, requirement-source matching) do not reduce either, so a descriptor carrying a requirement-bearing method beyond the minimal shape cannot be proved valid in the kernel.

Labels record the primitive a row needs, established from its premise types; the premise quoted beside each row is the evidence. A per-row failed proof is not stored for every row. The propositions themselves are true where the executable reference model evaluates them: the embedded model checks pass, `#guard` records the endpoint descriptor, the store and the token codec, and a scratch probe showed `native_decide` proves the endpoint descriptor (not committed, because the axiom audit forbids it).

## Per-theorem classification

### WITNESSED-CLASS

- `Authz.monotone_iff_pointwise_universal` [witness: `demoMonotoneIff`]
- `Authz.Descriptor.singleton_not_collection` [witness: `demoSingletonNotCollection`]
- `Authz.ancestor_permit_universal` [witness: `demoDownwardMonotone`]
- `Authz.freshId_fresh` [witness: `demoFreshIdFresh`]
- `Authz.universal_permit_fixed_resource` [witness: `demoUniversalPermitFixedResource`]
- `Authz.expanded_projection_exact` [witness: `demoExpandedProjectionExact`]
- `Authz.grant_policy_monotone_iff_universal` [witness ∀-general: `demoGrantPolicyMonotoneIff`]
- `Authz.additive_policy_allows_iff` [witness ∀-general: `demoAdditivePolicyAllowsIff`]
- `Authz.narrowGrant_selects` [witness: `demoNarrowGrantSelects`]
- `Authz.directGrants_exact` [witness: `demoDirectGrantsExact`]
- `Authz.directGrants_exact_under_ceiling` [witness: `demoDirectGrantsExactUnderCeiling`]
- `Authz.directGrants_additive` [witness: `demoDirectGrantsAdditive`]
- `Authz.directGrants_rejects_nonadditive` [witness: `demoDirectGrantsRejectsNonadditive`]
- `Authz.directGrants_rejects_invalid_ceiling_site` [witness: `demoDirectGrantsRejectsInvalidCeilingSite`]
- `Authz.directGrants_rejects_invalid_ceiling` [witness: `demoDirectGrantsRejectsInvalidCeiling`]
- `Authz.directGrants_rejects_ceiling_above` [witness: `demoDirectGrantsRejectsCeilingAbove`]
- `Authz.naive_scoped_ceiling_unsound` [witness: `demoNaiveScopedCeilingUnsound`]
- `Authz.scoped_decision_monotone` [witness: `demoScopedDecisionMonotone`]
- `Authz.directGrants_rules_additive` [witness: `demoDirectGrantsRulesAdditive`]
- `Authz.Rule.unknown_fault_fails_closed` [witness ∀-general: `demoUnknownFaultFailsClosed`]
- `Authz.decide_allow_of_more_facts` [witness: `demoDecideAllowOfMoreFacts`]
- `Authz.checkTarget_failed_read` [witness: `demoCheckTargetFailedRead`]
- `Authz.projected_offer_sound` [witness ∀-general: `demoProjectedOfferSound`]
- `Authz.method_offer_sound` [witness ∀-general: `demoMethodOfferSound`]
- `Authz.partial_offer_sound` [witness ∀-general: `demoPartialOfferSound`]
- `Authz.Grant.forbid_ignores_ceiling` [witness: `demoForbidIgnoresCeiling`]
- `Authz.invalid_selector_fails_closed` [witness: `demoInvalidSelectorFailsClosed`]
- `Authz.expanded_policy_exact` [witness ∀-general: `demoExpandedPolicyExact`]
- `Authz.expanded_policy_under_ceiling` [witness ∀-general: `demoExpandedPolicyUnderCeiling`]
- `Authz.compiled_grant_ceiling` [witness ∀-general: `demoCompiledGrantCeiling`]
- `Authz.widenName_contains_canonical` [witness: `demoWidenNameContainsCanonical`]
- `Authz.denied_binding_query` [witness: `demoDeniedBindingQuery`]
- `Authz.uniform_policy_denial_sound` [witness: `demoUniformPolicyDenial`]
- `Authz.uniform_policy_allow_sound` [witness: `demoUniformPolicyAllow`]
- `Authz.structural_denial_before_row` [witness ∀-general: `demoStructuralDenialBeforeRow`]
- `Authz.MethodDecl.declared_batch_parent` [witness: `demoDeclaredBatchParent`]
- `Authz.requirementsFor_congr_resolver` [witness ∀-general: `demoRequirementsForCongrResolver`]
- `Authz.canonical_offer_bindings` [witness ∀-general: `demoCanonicalOfferBindings`]
- `Authz.no_items_stays_atomic` [witness ∀-general: `demoNoItemsStaysAtomic`]
- `Authz.FieldGuards.effectiveMask_strips_output_only` [witness ∀-general: `demoEffectiveMaskStripsOutputOnly`]
- `Authz.FieldGuards.effectiveMask_oneof_sibling` [witness: `demoEffectiveMaskOneofSibling`]
- `Authz.FieldGuards.unmasked_update_writes_all` [witness ∀-general: `demoUnmaskedUpdateWritesAll`]
- `Authz.authorizeRequest_partial_proceed` [witness: `demoAuthorizeRequestPartialProceed`]
- `Authz.authorizeRequest_unhandled` [witness: `demoAuthorizeRequestUnhandled`]
- `Authz.Descriptor.registered_service_derived` [witness: `demoRegisteredServiceDerived`]
- `Authz.Descriptor.nameless_pure_handler_policy` [witness: `demoNamelessPureHandlerPolicy`]
- `Authz.Descriptor.registered_source_signature` [witness: `demoRegisteredSourceSignature`]
- `Authz.Descriptor.distinct_resources_disjoint` [witness: `demoDistinctResourcesDisjoint`]
- `Authz.Descriptor.explicit_permissions_exact` [precondition class witnessed]
- `Authz.MethodDecl.guard_covers_upsert_parent` [witness: `demoGuardCoversUpsertParent`]
- `Authz.FieldGuards.effectiveMask_unknown_population` [witness ∀-general: `demoEffectiveMaskUnknownPopulation`]
- `Authz.allow_before_row_sound` [witness ∀-general: `demoAllowBeforeRowSound`]
- `Authz.search_refusal_public` [witness: `demoSearchRefusalPublic`]
- `Authz.decideRequest_atomic_batch` [witness: `demoDecideRequestAtomicBatch`]
- `Authz.widenName_outside_patterns` [witness: `demoWidenNameOutsidePatterns`]
- `Authz.blocking_rule_denies` [witness: `demoBlockingRuleDenies`]
- `Authz.Domain.nonemptyRegion_iff` [witness: `demoNonemptyRegion`]
- `Authz.partition_total` [witness ∀-general: `demoPartitionTotal`]
- `Authz.partition_classifies` [witness: `demoPartitionClassifies`]
- `Authz.partition_inherits` [witness: `demoPartitionInherits`]
- `Authz.all_same_kind_children_absorbed` [witness: `demoSameKindChildrenAbsorbed`]
- `Authz.scoped_projection_total` [witness: `demoScopedProjectionTotal`]
- `Authz.grantShaped_publishes_child` [witness: `demoGrantShapedPublishesChild`]
- `Authz.Descriptor.projectContext_valid` [witness: `demoProjectContextValid`]
- `Authz.projectAnchor_valid_site` [witness: `demoProjectAnchorValidSite`]
- `Authz.evaluateScope_sound` [witness ∀-general: `demoEvaluateScopeSound`]
- `Authz.direct_claim_within` [witness: `demoDirectClaimWithin`]
- `Authz.direct_claim_sound` [witness ∀-general: `demoDirectClaimSound`]
- `Authz.direct_claims_exact` [witness ∀-general: `demoDirectClaimsExact`]
- `Authz.directRules_rejects` [witness: `demoDirectRulesRejects`]
- `Authz.context_private_twins` [witness ∀-general: `demoContextPrivateTwins`]
- `Authz.Query.duplicate_anchors_rejected` [witness: `demoDuplicateAnchorsRejected`]
- `Authz.as_written_query_uses_supplied_name` [witness ∀-general: `demoAsWrittenQueryUsesSuppliedName`]
- `Authz.Query.response_private_twins` [precondition class witnessed]
- `Authz.Query.distinct_stamps` [witness: `demoDistinctStamps`]
- `Authz.Disclosure.hidden_read` [witness: `demoHiddenRead`]
- `Authz.Disclosure.other_collection` [witness: `demoOtherCollection`]
- `Authz.Disclosure.hidden_indirect_read` [witness: `demoHiddenIndirectRead`]
- `Authz.Disclosure.anchor_opacity` [witness ∀-general: `demoAnchorOpacity`]
- `Authz.phase_denial_precedes_rows` [witness ∀-general: `demoPhaseDenialPrecedesRows`]
- `Authz.lookup_preflight_denial` [witness: `demoLookupPreflightDenial`]
- `Authz.lookup_checks_primary_resolution` [witness: `demoLookupChecksPrimaryResolution`]
- `Authz.lookup_nonmember` [witness: `demoLookupNonmember`]
- `Authz.batchRequestStatus_parent_denied` [witness ∀-general: `demoBatchRequestStatusParentDenied`]
- `Authz.Query.response_private_forbid_absent` [witness ∀-general: `demoResponsePrivateForbidAbsent`]
- `Authz.inconclusive_lookup_diagnostic` [witness: `demoInconclusiveLookupDiagnostic`]
- `Authz.readMethods_effect_independent` [witness: `demoReadMethodsEffectIndependent`]
- `Authz.reachable_public_rule_read` [precondition class witnessed]
- `Authz.policy_trace_admissible` [witness: `demoPolicyTraceAdmissible`]
- `Authz.reachable_grant_sites` [witness: `demoReachableGrantSites`]
- `Authz.reachable_as_written_rules` [witness ∀-general: `demoReachableAsWrittenRules`]
- `Authz.admissible_no_private_obstruction` [witness ∀-general: `demoAdmissibleNoPrivateObstruction`]
- `Authz.admissible_response_private_twins` [witness ∀-general: `demoAdmissibleResponsePrivateTwins`]
- `Authz.reachable_no_private_obstruction` [witness ∀-general: `demoReachableNoPrivateObstruction`]
- `Authz.reachable_response_private_twins` [witness ∀-general: `demoReachableResponsePrivateTwins`]
- `Authz.canName_resource_sound` [witness: `demoCanNameResourceSound`]
- `Authz.rejected_commit_retains_store` [witness: `demoRejectedCommitRetainsStore`]
- `Authz.dispatch_service_or_ceiling_discard` [witness: `demoDispatchServiceDiscard`]
- `Authz.foreign_or_expired_reply_discard` [witness: `demoForeignOrExpiredDiscard`]
- `Authz.covering_reply_establishes_floor` [witness: `demoCoveringReplyEstablishesFloor`]
- `Authz.no_resurrected_allow` [witness: `demoNoResurrectedAllow`]
- `Authz.conflict_at_name` [witness: `demoConflictAtName`]
- `Authz.conflict_survives_expiry` [witness ∀-general: `demoConflictSurvivesExpiry`]
- `Authz.offer_allow_one_snapshot` [witness: `demoOfferAllowOneSnapshot`]
- `Authz.duplicate_context_identity_discard` [witness: `demoDuplicateContextDiscard`]
- `Authz.old_session_discard` [witness: `demoOldSessionDiscard`]
- `Authz.scoped_claims_cannot_prove_grant_shaped` [witness ∀-general: `demoScopedClaimsCannotProveGrantShaped`]
- `Authz.scope_no_resurrection` [witness: `demoScopeNoResurrection`]
- `Authz.scope_conflict_survives_expiry` [witness ∀-general: `demoScopeConflictSurvivesExpiry`]
- `Authz.stale_generation_discard` [witness: `demoStaleGenerationDiscard`]
- `Authz.accepted_subject_change_floor` [witness: `demoAcceptedSubjectChangeFloor`]
- `Authz.stale_subject_change_preserves_state` [witness: `demoStaleSubjectChange`]
- `Authz.trace_bounds_frame_serial` [witness ∀-general: `demoTraceBounds`]
- `Authz.usableRegions_no_resurrection` [witness: `demoUsableRegionsNoResurrection`]
- `Authz.RootReply.complete_root` [witness: `demoCompleteRoot`]
- `Authz.root_superseded_discard` [witness ∀-general: `demoRootSupersededDiscard`]
- `Authz.root_incomplete_clears` [witness: `demoRootIncompleteClears`]
- `Authz.root_cleared_unloaded` [witness ∀-general: `demoRootClearedUnloaded`]
- `Authz.root_expired_unloaded` [witness ∀-general: `demoRootExpiredUnloaded`]
- `Authz.RootClient.evaluate_active` [witness ∀-general: `demoEvaluateActive`]
- `Authz.root_floor_retained_on_incomplete` [witness: `demoRootFloorRetainedOnIncomplete`]
- `Authz.root_refresh_on_etag_change` [witness: `demoRefreshOnEtagChange`]
- `Authz.root_trace_fresh` [witness ∀-general: `demoRootTraceFresh`]
- `Authz.root_no_resurrection` [witness: `demoRootNoResurrection`]
- `Authz.root_allow_provenance` [witness: `demoRootAllowProvenance`]
- `Authz.root_offer_provenance` [witness: `demoRootOfferProvenance`]

### DATA-ONLY

- `Authz.EndpointExample.fixed_parent_rejected`
- `Authz.Ceiling.permits_meet`
- `Authz.decideGrants_underCeiling`
- `Authz.ServerOptions.available_sources`
- `Authz.Authorization.complete_iff`
- `Authz.Ceiling.permits_intersect`
- `Authz.decide_permit_ceiling`
- `Authz.partialRequirements_count`
- `Authz.SubjectResetExample.same_revision_different_subjects`
- `Authz.pre_row_denial_sound`
- `Authz.FieldGuards.effectiveMask_upsert_mono`
- `Authz.authorizeRequest_checked`
- `Authz.mergeCells_exact`
- `Authz.mergeCells_nested_same_kind`
- `Authz.Query.shape_ordered_holes`
- `Authz.Disclosure.hidden_collision_denial_payload`
- `Authz.Disclosure.authorized_create_distinguishes`
- `Authz.LookupExample.joined_fault_witness`
- `Authz.Query.BoundaryExample.private_change_at_boundary`
- `Authz.Query.BoundaryExample.private_change_at_sibling`
- `Authz.Query.BoundaryExample.private_change_at_company_and_sibling`
- `Authz.acceptPrivateRule_iff`
- `Authz.trace_preserves_service`
- `Authz.RootClient.view_single`
- `Authz.root_dispatch_uses_lastToken`
- `Authz.root_floor_retained_on_denied`
- `Authz.root_floor_cleared_on_signIn`

### KERNEL-STUCK

- `Authz.matched_lookup_authorized` [kernel-stuck: Json decoding does not reduce; premise `(completeResourceLookup d request rules store opts p).status = .ok`]
- `Authz.missing_lookup_checks_all` [kernel-stuck: Json decoding does not reduce; premise `(completeResourceLookup d request rules store opts p).status = .ok`]
- `Authz.projected_decision` [kernel-stuck: `List.mergeSort` is @[irreducible]; premise `c ∈ regionClaims rules key anchor d opts`]
- `Authz.method_offer_canonical_allow` [kernel-stuck: Json decoding does not reduce; premise `offerRequest d (projectedTrace d.service session policy d.keyDomains events) method request now ceiling unresolved guards = .si...`]
- `Authz.method_partial_offer_sound` [kernel-stuck: Json decoding does not reduce; premise `offerRequest d (projectedTrace d.service session policy d.keyDomains events) method request now ceiling unresolved guards = .pa...`]
- `Authz.method_offer_canonical_deny` [kernel-stuck: Json decoding does not reduce; premise `offerRequest d (projectedTrace d.service session policy d.keyDomains events) method request now ceiling unresolved guards = .si...`]
- `Authz.method_partial_canonical` [kernel-stuck: Json decoding does not reduce; premise `offerRequest d (projectedTrace d.service session policy d.keyDomains events) method request now ceiling unresolved guards = .pa...`]
- `Authz.regionAllowed_sound` [kernel-stuck: `List.mergeSort` is @[irreducible]; premise `regionAllowed d rules r q subtree opts = true`]
- `Authz.authorizeRequest_target_sound` [kernel-stuck: Json decoding does not reduce; premise `req ∈ serverBindings d m request opts false ++ (if m.isBatch then serverBindings d m request opts true else [])`]
- `Authz.authorizeRequest_outer_accepts` [kernel-stuck: Json decoding does not reduce; premise `r ∈ serverBindings d m request opts false`]
- `Authz.hoisted_target_values` [kernel-stuck: Json decoding does not reduce; premise `(requestField request name == .null) = false`]
- `Authz.requirementsFor_phase` [kernel-stuck: Json decoding does not reduce; premise `r ∈ requirementsFor d m request unresolved guards resolve (some phase)`]
- `Authz.method_offer_authorizes` [kernel-stuck: Json decoding does not reduce; premise `if m.isBatch then batchHasAuthority d m request opts (serverBindings d m request opts true) = true else serverBindings d m requ...`]
- `Authz.batchRequestStatus_item_sound` [kernel-stuck: Json decoding does not reduce; premise `req ∈ requirementsFor d m request (fun _ => some []) opts.guards (opts.names.canonical d.resourcePatterns) (some true)`]
- `Authz.FieldGuards.written_writable` [kernel-stuck: Json decoding does not reduce; premise `written m request i upsert = some paths`]
- `Authz.authorizeRequest_outer_denial` [kernel-stuck: Json decoding does not reduce; premise `(serverBindings d m request opts false).any BoundRequirement.unbound = false`]
- `Authz.decideRequest_filtered_search` [kernel-stuck: Json decoding does not reduce; premise `(serverBindings d m request opts false).any (fun r => r.unbound || r.resolverFault) = false`]
- `Authz.decideRequest_wildcard_list` [kernel-stuck: Json decoding does not reduce; premise `serverBindings d m request opts false = [r]`]
- `Authz.method_offer_refuses` [kernel-stuck: Json decoding does not reduce; premise `serverBindings d m request opts true = []`]
- `Authz.authorize_wildcard_list` [kernel-stuck: Json decoding does not reduce; premise `serverBindings d m request opts false = [r]`]
- `Authz.grouped_receipt_origin` [kernel-stuck: `List.mergeSort` is @[irreducible]; premise `Query.queryPermissionContexts view world stamp asked = .ok packed`]
- `Authz.grouped_offer_sound` [kernel-stuck: `List.mergeSort` is @[irreducible]; premise `Query.queryPermissionContexts view world stamp asked = .ok packed`]
- `Authz.wildcard_list_offer_authorizes` [kernel-stuck: Json decoding does not reduce; premise `serverBindings d m request opts false = [r]`]
- `Authz.GroupedReply.canonical_fields_of_query` [kernel-stuck: `List.mergeSort` is @[irreducible]; premise `queryPermissionContexts v w stamp asked = .ok r`]
- `Authz.Query.packed_claim_origin` [kernel-stuck: `List.mergeSort` is @[irreducible]; premise `queryPermissionContexts v w stamp asked = .ok reply`]
- `Authz.usableRegions_sound` [kernel-stuck: `List.mergeSort` is @[irreducible]; premise `r ∈ usableRegions s keys key now maximum`]
- `Authz.grantShaped_publishes_merged` [kernel-stuck: `List.mergeSort` is @[irreducible]; premise `c ∈ mergeCells .grantShaped (partition rules key (bounds rules key anchor d))`]
- `Authz.lookup_denial_before_storage` [kernel-stuck: Json decoding does not reduce; premise `bindResourceLookup d method request rules a opts = .bound p`]
- `Authz.projecting_denial_precedes_discovery` [kernel-stuck: `List.mergeSort` is @[irreducible]; premise `(regionClaims rules r.key (disclosureAnchor d domain) domain {nonprojecting := false, canName := opts.canName}).isEmpty = false`]
- `Authz.resource_lookup_opacity` [kernel-stuck: Json decoding does not reduce; premise `bindResourceLookup d method request rules s (opts.withLookup mapA) = .bound p`]
- `Authz.batchRequestStatus_step3_private` [kernel-stuck: Json decoding does not reduce; premise `batchNeedsParentProof d m request opts (requirementsFor d m request (fun _ => some []) opts.guards (opts.names.canonical d.reso...`]
- `Authz.batchRequestStatus_step4_parent` [kernel-stuck: Json decoding does not reduce; premise `r ∈ batchGeometry (physicalBatchItem d m request opts) (requirementsFor d m request (fun _ => some []) opts.guards (opts.names....`]
- `Authz.Query.response_alias_disclosure` [kernel-stuck: `List.mergeSort` is @[irreducible]; premise `queryPermissionContexts v w stamp asked = .ok reply`]
- `Authz.independent_field_authorized` [kernel-stuck: Json decoding does not reduce; premise `(completeResourceLookup d request rules store opts p).status = .ok`]
- `Authz.inconclusive_lookup_opacity` [kernel-stuck: Json decoding does not reduce; premise `bindResourceLookup d method request rules s (ServerOptions.withLookup opts mapA) = .bound p`]
- `Authz.denied_match_uses_absent_diagnostic` [kernel-stuck: Json decoding does not reduce; premise `(completeResourceLookup d request rules store opts p).status = .denied`]
- `Authz.indirect_upsert_checks_each_parent` [kernel-stuck: Json decoding does not reduce; premise `(completeResourceLookup d request rules store opts plan).status = .notFound`]
- `Authz.direct_upsert_denied_key` [kernel-stuck: Json decoding does not reduce; premise `(completeResourceLookup d request rules store opts p).status = .denied`]
- `Authz.readAuthorized_all_targets` [kernel-stuck: Json decoding does not reduce; premise `readAuthorized d method request rules observedKey anchor = true`]
- `Authz.grouped_reply_respects_maxProfile` [kernel-stuck: `List.mergeSort` is @[irreducible]; premise `Query.queryPermissionContexts view world stamp asked = .ok packed`]
- `Authz.Query.response_stamp` [kernel-stuck: `List.mergeSort` is @[irreducible]; premise `queryPermissionContexts v w stamp asked = .ok reply`]

### BLOCKED

- `Authz.universal_permit_singleton` [needs private registration helpers (reflectedType); the kernel cannot reduce it]
- `Authz.grant_policy_universal_singleton` [needs private registration helpers (reflectedType); the kernel cannot reduce it]
- `Authz.checkTarget_row_complete` [needs Except has no DecidableEq; the kernel cannot reduce it]
- `Authz.coveredByParent_sound` [needs List.mergeSort; the kernel cannot reduce it]
- `Authz.batch_parent_authorizes_without_rows` [needs List.mergeSort; the kernel cannot reduce it]
- `Authz.method_partial_offer_authorizes` [needs Json decoding / Except equality; the kernel cannot reduce it]
- `Authz.batch_ok_has_active_permission` [needs Json decoding / Except equality; the kernel cannot reduce it]
- `Authz.Descriptor.guarded_parents_declared` [needs private registration helpers (reflectedType); the kernel cannot reduce it]
- `Authz.projection_no_mixed_overlap` [needs List.mergeSort; the kernel cannot reduce it]
- `Authz.grantShaped_publishes_after_absorption` [needs List.mergeSort; the kernel cannot reduce it]
- `Authz.batch_ok_hoisted_fields_match` [needs Json decoding / Except equality; the kernel cannot reduce it]
- `Authz.reachable_private_rules` [needs private registration helpers (reflectedType); the kernel cannot reduce it]
- `Authz.reachable_key_domain` [needs private registration helpers (reflectedType); the kernel cannot reduce it]
- `Authz.revocation_never_rolls_back` [kernel-stuck: `String.splitOnAux` is @[irreducible]; premise `decodeSnapshotToken r.token = some rev`]
- `Authz.GroupedReply.canonical_claim_in_table` [needs Json decoding / Except equality; the kernel cannot reduce it]
- `Authz.root_fenced_no_rollback` [kernel-stuck: `String.splitOnAux` is @[irreducible]; premise `decodeSnapshotToken tok = some rev`]

### OPEN

- `Authz.create_collision_requires_read`
- `Authz.batchRequestStatus_step3_validation`
- `Authz.batch_ok_unique_resources`
- `Authz.GroupedReply.received_context_valid`
- `Authz.GroupedReply.canonical_received_stamp`
- `Authz.GroupedReply.canonical_received_envelope`

