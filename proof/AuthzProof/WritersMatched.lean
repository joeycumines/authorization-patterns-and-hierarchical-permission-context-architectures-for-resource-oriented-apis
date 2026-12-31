module
public import AuthzProof.CreatingMethods
public import AuthzProof.CatalogFacts

/-! §4.5. **No standard writer is served without its guards.** Take any method that a catalog serves. If its name, request and response
    make it a standard writer of a resource that its own package declares, then either no writable path of that resource reaches a guard,
    or the method writes that resource and knows every guard on it. Declaring the permissions one by one changes nothing. Neither does
    leaving the method to a handler or undeclared, or taking it from another service. -/

@[expose] public section
open Aeneas.Bounded authz
set_option linter.deprecated.syntax false
set_option autoImplicit false

namespace AuthzProof.SchemaRules
open Gives Binder

/-- A message of this package declares the resource. -/
def DeclaredIn (s : Schema) (package : Str) (r : Resource) : Prop :=
  ∃ m f v, m ∈ s.messages.val ∧ s.files.val[m.file.val]? = some f ∧ f.package = package ∧ ResourceOption s m f (.Ok (some v)) ∧
    ResourceDecl m.name v false (.Ok r)

/-- What `d` writes is `r`, and it knows the guards of `r`. -/
def Guards (s : Schema) (input : Message) (d : descriptor.Method) (r : Resource) : Prop :=
  ∃ a w, d.address = some a ∧ a.resource_type = r.resource_type ∧ d.writer = some w ∧ ShapeWriter s input r a (.Ok (some w)) ∧ WriterShape s r (.Ok w.shape)

/-- No resource of this package that the RPC may write has a guard that `d` misses. -/
def Watches (s : Schema) (package : Str) (rpc : Rpc) (input output : Message) (d : descriptor.Method) : Prop :=
  StandardRequest package rpc → ∀ r op, DeclaredIn s package r → Fits package rpc output r op → WritesFields op → HasGuard s r (.Ok false) ∨ Guards s input d r

/-- The schema has the RPC's request and response messages. -/
def Typed (s : Schema) (rpc : Rpc) (input output : Message) : Prop :=
  Scan.Lookup (fun m : Message => m.name = rpc.input) s.messages.val (some input) ∧
    Scan.Lookup (fun m : Message => m.name = rpc.output) s.messages.val (some output)

/-- The method comes from this RPC, and watches what it writes. -/
def Watched (s : Schema) (d : descriptor.Method) : Prop :=
  ∃ svc ∈ s.services.val, ∃ rpc ∈ svc.methods.val, ∃ f, s.files.val[svc.file.val]? = some f ∧ RpcPath svc.name rpc.name d.rpc ∧
    (d.disposition = .Requirements → ∃ input output, Typed s rpc input output) ∧
    ∀ input output, Typed s rpc input output → Watches s f.package rpc input output d

theorem option_one {s : Schema} (linked : Ready s) {m : Message} {f a b} (here : s.files.val[m.file.val]? = some f) (x : ResourceOption s m f a)
    (y : ResourceOption s m f b) : a = b := by
  have law := annotation_gives here m.options (tag 1053) linked.resource
  exact Result.ok.inj (((law.iff _).mpr x).symm.trans ((law.iff _).mpr y))

theorem decl_one {name v b x y} (fit : Fit v) (h : ResourceDecl name v b x) (k : ResourceDecl name v b y) : x = y := by
  have law := resource_gives name fit b
  exact Result.ok.inj (((law.iff _).mpr h).symm.trans ((law.iff _).mpr k))

/-- Not needing a plural refuses less. -/
theorem decl_optional {name v r} (h : ResourceDecl name v true (.Ok r)) : ResourceDecl name v false (.Ok r) := by
  obtain ⟨_, ty, h⟩ := Then.ok h
  refine .inl ⟨_, ty, ?_⟩
  obtain ⟨parts, split_, h⟩ := h
  refine ⟨parts, split_, ?_⟩
  split at h
  · rcases h with ⟨good, h⟩ | ⟨_, bad⟩
    · obtain ⟨_, plural, h⟩ := Then.ok h
      rcases h with ⟨ok, h⟩ | ⟨_, bad⟩
      · exact .inl ⟨good, .inl ⟨_, plural, .inl ⟨.inl (ok.resolve_right fun no => Bool.noConfusion no.1), h⟩⟩⟩
      · cases bad
    · cases bad
  · cases h

/-- A package's own resources are all among its local ones. -/
theorem local_has {s package rs r} (linked : Ready s) (h : LocalResources s package (.Ok rs)) (r_ : DeclaredIn s package r) : r ∈ rs.val := by
  obtain ⟨m, f, v, mm, here, same, opt, decl⟩ := r_
  let R := fun (v w : Vec Resource) => ∀ y ∈ v.val, y ∈ w.val
  have one {a x b} (h : LocalResource s package a x (.Ok b)) : R a b ∧ (x = m → r ∈ b.val) := by
    obtain ⟨g, at_, ⟨pkg, h⟩ | ⟨no, e⟩⟩ := h
    · obtain ⟨w, ann, h⟩ := Then.ok h
      cases w with
      | none =>
        cases h
        refine ⟨fun _ y => y, fun e => ?_⟩
        subst e
        cases at_.symm.trans here
        cases option_one linked here opt ann
      | some w =>
        rcases h with ⟨_, bad⟩ | ⟨_, h⟩
        · cases bad
        obtain ⟨q, read, h⟩ := Then.ok h
        obtain ⟨_, _, h⟩ := Then.ok h
        obtain ⟨_, _, _, eq, e⟩ := Then.ok h
        cases e
        refine ⟨fun y my => by rw [eq]; exact List.mem_append_left _ my, fun e => ?_⟩
        subst e
        cases at_.symm.trans here
        cases option_one linked here opt ann
        cases decl_one (annotation_fit ann) decl (decl_optional read)
        rw [eq]; exact List.mem_append_right _ List.mem_cons_self
    · cases e
      refine ⟨fun _ y => y, fun e => ?_⟩
      subst e
      cases at_.symm.trans here
      exact (no same).elim
  obtain ⟨_, all⟩ := kept_on (R := R) (fun _ _ y => y) (fun h g y m => g y (h y m)) (fun h => (one h).1) h
  obtain ⟨_, _, step, on⟩ := all m mm
  exact on r ((one step).2 rfl)

theorem decl_message {name v b r} (h : ResourceDecl name v b (.Ok r)) : r.message = name := by
  obtain ⟨_, _, parts, _, h⟩ := Then.ok h
  split at h
  · rcases h with ⟨_, h⟩ | ⟨_, bad⟩
    · obtain ⟨_, _, ⟨_, h⟩ | ⟨_, bad⟩⟩ := Then.ok h
      · obtain ⟨_, _, ⟨_, bad⟩ | ⟨_, ⟨_, bad⟩ | ⟨_, h⟩⟩⟩ := Then.ok h
        · cases bad
        · cases bad
        obtain ⟨_, _, h⟩ := Then.ok h
        obtain ⟨_, done⟩ := Goes.finish h
        cases done; rfl
      · cases bad
    · cases bad
  · cases h

theorem same_message {s : Schema} (names : NameTables.Indexed s) {a b : Message} (ha : a ∈ s.messages.val) (hb : b ∈ s.messages.val) (e : a.name = b.name) : a = b := by
  obtain ⟨i, hi⟩ := List.getElem?_of_mem ha
  obtain ⟨j, hj⟩ := List.getElem?_of_mem hb
  cases NameTables.alone names.message_names hi hj e
  exact Option.some.inj (hi.symm.trans hj)

/-- A message declares one resource. -/
theorem declared_one {s : Schema} (linked : Ready s) {p q a b} (ha : DeclaredIn s p a) (hb : DeclaredIn s q b) (e : a.message = b.message) : a = b := by
  obtain ⟨m, f, v, mm, here, _, opt, decl⟩ := ha
  obtain ⟨n, g, w, mn, there, _, opt', decl'⟩ := hb
  cases same_message linked.indexed mm mn ((decl_message decl).symm.trans (e.trans (decl_message decl')))
  cases here.symm.trans there
  cases option_one linked here opt opt'
  exact Result.ok.inj (congrArg _ (core.result.Result.Ok.inj (decl_one (annotation_fit opt) decl decl')))

theorem local_declared {s package rs} (h : LocalResources s package (.Ok rs)) : ∀ r ∈ rs.val, DeclaredIn s package r := by
  have inv := Goes.through h (fun v => ∀ r ∈ v.val, DeclaredIn s package r) (by simp) (fun m mm v w good step => ?_)
  · obtain ⟨_, good, same⟩ := inv; cases same; exact good
  obtain ⟨f, here, ⟨pkg, step⟩ | ⟨_, e⟩⟩ := step
  case inr => cases e; exact good
  obtain ⟨_ | v, ann, step⟩ := Then.ok step
  · cases step; exact good
  rcases step with ⟨_, bad⟩ | ⟨_, step⟩
  · cases bad
  obtain ⟨q, read, step⟩ := Then.ok step
  obtain ⟨_, _, step⟩ := Then.ok step
  obtain ⟨_, _, _, eq, e⟩ := Then.ok step
  cases e
  intro x mx
  rw [eq] at mx
  rcases List.mem_append.mp mx with old | last
  · exact good x old
  · cases List.mem_singleton.mp last; exact ⟨m, f, v, mm, here, pkg, ann, decl_optional read⟩

theorem roster_declared {p ms own} (sources : RosterSources p ms) (h : Combined ms (.Ok own)) : ∀ r ∈ own.val, ∃ package, DeclaredIn p.schema package r := by
  have inv := Goes.through h (fun st => ∀ r ∈ st.1.val, ∃ package, DeclaredIn p.schema package r) (by simp) (fun m hm _ _ good step => ?_)
  · obtain ⟨_, good, same⟩ := inv; cases same; exact good
  rcases step with ⟨_, same⟩ | ⟨_, _, _, h⟩
  · cases same; exact good
  obtain ⟨_, insert, same⟩ := Then.ok h
  cases same
  have valid : ∀ r ∈ m.2.2.2.val, ∃ package, DeclaredIn p.schema package r := by
    rcases sources.2 m hm with empty | decl
    · simp [empty]
    · exact fun r mr => ⟨_, local_declared decl r mr⟩
  have keep := Goes.through insert (fun v => ∀ r ∈ v.val, ∃ package, DeclaredIn p.schema package r) good (fun x mem _ _ good turn => ?_)
  · obtain ⟨_, good, eq⟩ := keep; cases eq; exact good
  obtain ⟨_, _, _, eq, e⟩ := turn.ok
  cases e
  intro y my
  rw [eq] at my
  rcases List.mem_append.mp my with old | last
  · exact good y old
  · cases List.mem_singleton.mp last; exact valid _ mem

/-- For an RPC of another service, a guarded resource of the RPC's own package that its name writes is considered too. -/
theorem imported_has {s package rpc roster rs r op} (linked : Ready s) (own : ∀ q ∈ roster.val, ∃ package, DeclaredIn s package q)
    (h : ImportResources s package rpc roster (.Ok rs)) (r_ : DeclaredIn s package r)
    (names : First r rpc.name.bytes.val op) (writes : WritesFields op) : HasGuard s r (.Ok false) ∨ r ∈ rs.val := by
  have whole := r_
  obtain ⟨m, f, v, mm, here, same, opt, decl⟩ := r_
  let R := fun (v w : Vec Resource) => ∀ y ∈ v.val, y ∈ w.val
  have grows {a x b} (h : ImportedResource s package rpc roster a x (.Ok b)) : R a b := by
    rcases h.ok with rfl | ⟨_, _, _, eq, _⟩
    · exact fun _ y => y
    · exact fun y my => by rw [eq]; exact List.mem_append_left _ my
  obtain ⟨old, all⟩ := kept_on (R := R) (fun _ _ y => y) (fun h g y m => g y (h y m)) grows h
  by_cases there : InRoster roster m.name
  · obtain ⟨q, mq, e⟩ := there
    obtain ⟨_, dq⟩ := own q mq
    cases declared_one linked dq whole (e.trans (decl_message decl).symm)
    exact .inr (old _ mq)
  obtain ⟨a, b, step, on⟩ := all m mm
  obtain ⟨g, at_, ⟨_, step⟩ | ⟨no, _⟩⟩ := step
  case inr => cases at_.symm.trans here; exact (no ⟨same, there⟩).elim
  cases at_.symm.trans here
  obtain ⟨_, ann, step⟩ := Then.ok step
  cases option_one linked here opt ann
  obtain ⟨_, read, step⟩ := step
  cases decl_one (annotation_fit ann) decl read
  rcases step with ⟨_, step⟩ | ⟨no, _⟩
  case inr => exact (no ⟨op, names, writes⟩).elim
  obtain ⟨b, has, ⟨_, _, eq, e⟩ | ⟨no, _⟩⟩ := Then.ok step
  · cases e; exact .inr (on _ (by rw [eq]; exact List.mem_append_right _ List.mem_cons_self))
  · cases b
    · exact .inl has
    · exact (no rfl).elim

/-- What a writer addresses is of the resource's type. -/
theorem addressed_type {s input r op a} (h : AddressRule s input r op (.Ok a)) (writes : WritesFields op) : a.resource_type = r.resource_type ∧ a.operation = op := by
  have item {ps named} (h : CreateItem r ps named (.Ok a)) : a.resource_type = r.resource_type ∧ a.operation = .BatchCreate := by
    rcases h with ⟨_, e⟩ | ⟨_, e⟩ <;> cases e <;> exact ⟨rfl, rfl⟩
  unfold AddressRule at h
  rcases writes with rfl | rfl | rfl | rfl <;> dsimp only at h
  · obtain ⟨_, _, h⟩ := h
    obtain ⟨_, _, e⟩ := Then.ok h
    cases e; exact ⟨rfl, rfl⟩
  · obtain ⟨_, _, h⟩ := Then.ok h
    obtain ⟨_, _, e⟩ := Then.ok h
    cases e; exact ⟨rfl, rfl⟩
  · obtain ⟨_, _, h⟩ := h
    obtain ⟨_, _, h⟩ := Then.ok h
    obtain ⟨_, _, ⟨_, h⟩ | ⟨_, h⟩⟩ := Then.ok h
    · obtain ⟨_, _, h⟩ := Then.ok h
      obtain ⟨_, _, h⟩ := Then.ok h
      exact item h
    · exact item h
  · obtain ⟨_, _, h⟩ := Then.ok h
    obtain ⟨_, _, h⟩ := Then.ok h
    obtain ⟨_, _, h⟩ := Then.ok h
    obtain ⟨_, _, _, _, e⟩ := Then.ok h
    cases e; exact ⟨rfl, rfl⟩

theorem writer_shape {s input r a w} (writes : WritesFields a.operation) (h : ShapeWriter s input r a (.Ok w)) :
    ∃ x, w = some x ∧ WriterShape s r (.Ok x.shape) := by
  have finish {body op up} (h : FinishWriter s r a body op up (.Ok w)) : ∃ x, w = some x ∧ WriterShape s r (.Ok x.shape) := by
    obtain ⟨_, built, e⟩ := Then.ok h; cases e; exact ⟨_, rfl, built⟩
  have body {create m} (h : WriterBody s r a create m (.Ok w)) : ∃ x, w = some x ∧ WriterShape s r (.Ok x.shape) := by
    obtain ⟨_, _, _, _, h⟩ := Then.ok h
    cases create
    · obtain ⟨_, _, h⟩ := h; obtain ⟨_, _, h⟩ := Then.ok h; exact finish h
    · exact finish h
  have request {create} (h : WriterRequest s input r a create (.Ok w)) : ∃ x, w = some x ∧ WriterShape s r (.Ok x.shape) := by
    unfold WriterRequest at h
    split at h
    · obtain ⟨_, _, h⟩ := Then.ok h; exact body h
    · exact body h
  unfold ShapeWriter at h
  rcases writes with e | e | e | e <;> rw [e] at h <;> exact request h

theorem guards_known {s input r a d w} (at_ : d.address = some a) (type : a.resource_type = r.resource_type) (writes : WritesFields a.operation)
    (is : d.writer = w) (h : ShapeWriter s input r a (.Ok w)) : Guards s input d r := by
  obtain ⟨x, rfl, built⟩ := writer_shape writes h
  exact ⟨a, x, at_, type, is, h, built⟩

/-- The RPC resolves, and `d` watches what it writes. `rs` are the resources it was matched against. -/
def Resolved (s : Schema) (package : Str) (rpc : Rpc) (path : Str) (rs : List Resource) (d : descriptor.Method) : Prop :=
  d.rpc = path ∧ ∃ input output,
    Scan.Lookup (fun m : Message => m.name = rpc.input) s.messages.val (some input) ∧ Scan.Lookup (fun m : Message => m.name = rpc.output) s.messages.val (some output) ∧
    (StandardRequest package rpc → ∀ r op, r ∈ rs → Fits package rpc output r op → WritesFields op → HasGuard s r (.Ok false) ∨ Guards s input d r)

theorem standard_watched {s svc rpc rs path opts m f} (here : s.files.val[svc.file.val]? = some f)
    (read : StandardMethod (LayoutOf s svc rpc rs) s rpc path f.package opts rs (.Ok m)) : Resolved s f.package rpc path rs.val m := by
  rcases read with ⟨_, read⟩ | ⟨_, bad⟩
  case inr => cases bad
  obtain ⟨_ | input, inside, read⟩ := read
  · cases read
  obtain ⟨_ | output, outside, read⟩ := read
  · cases read
  obtain ⟨found, matched, read⟩ := Then.ok read
  obtain ⟨⟨_, a⟩, rfl, ⟨_, bad⟩ | ⟨_, r, at_, read⟩⟩ := Then.ok read
  · cases bad
  obtain ⟨vars, _, ⟨_, read⟩ | ⟨_, bad⟩⟩ := Then.ok read
  case inr => cases bad
  have finish (h : StandardRequirements (LayoutOf s svc rpc rs) s rpc path input output r a.operation (WithVariables a vars) vars (.Ok m)) :
      Resolved s f.package rpc path rs.val m := by
    obtain ⟨_, _, h⟩ := h
    obtain ⟨_, _, _, _, h⟩ := Then.ok h
    obtain ⟨w, writer, h⟩ := Then.ok h
    obtain ⟨_, _, e⟩ := Then.ok h
    cases e
    refine ⟨rfl, input, output, inside, outside, fun _ q op mq fit writes => ?_⟩
    rcases Identified.guards here matched mq fit writes with free | ⟨i, b, e, there, addr⟩
    · exact .inl free
    cases e
    cases at_.symm.trans there
    obtain ⟨type, same⟩ := addressed_type addr writes
    exact .inr (guards_known rfl type (show WritesFields a.operation by rw [same]; exact writes) rfl writer)
  obtain ⟨_, _, ⟨_, h⟩ | ⟨_, h⟩⟩ := Then.ok read
  · obtain ⟨_, _, h⟩ := Then.ok h; exact finish h
  · exact finish h

theorem explicit_watched {s available api svc rpc own path opts free m f} (here : s.files.val[svc.file.val]? = some f)
    (read : DeclaredMethod (Explicit s available api svc rpc own) s rpc path opts free (.Ok m)) : Resolved s f.package rpc path own.val m := by
  obtain ⟨_ | input, inside, read⟩ := read
  · cases read
  obtain ⟨_ | output, outside, read⟩ := read
  · cases read
  obtain ⟨records, _, ⟨_, bad⟩ | ⟨_, read⟩⟩ := Then.ok read
  · cases bad
  obtain ⟨rs, required, ⟨_, bad⟩ | ⟨_, read⟩⟩ := Then.ok read
  · cases bad
  have attached {base} (named : base.rpc = path)
      (h : AttachDeclared (Explicit s available api svc rpc own) input output opts free base (.Ok m)) : Resolved s f.package rpc path own.val m := by
    obtain ⟨mid, shape, _, _, h⟩ := Then.ok h
    have known : Resolved s f.package rpc path own.val mid := by
      obtain ⟨g, there, shape⟩ := shape
      cases here.symm.trans there
      rcases shape with ⟨_, found, matched, h⟩ | ⟨no, e⟩
      case inr => cases e; exact ⟨named, input, output, inside, outside, fun yes => (no yes).elim⟩
      match found with
      | .Err _ => cases h
      | .Ok (.Err _) =>
        cases h
        refine ⟨named, input, output, inside, outside, fun _ q op mq fit writes => ?_⟩
        rcases Identified.guards here matched mq fit writes with free | ⟨i, b, e, _⟩
        · exact .inl free
        · cases e
      | .Ok (.Ok (i, a)) =>
        obtain ⟨r, at_, vars, declared, h⟩ := h
        obtain ⟨w, writer, e⟩ := Then.ok h
        cases e
        refine ⟨named, input, output, inside, outside, fun _ q op mq fit writes => ?_⟩
        rcases Identified.guards here matched mq fit writes with free | ⟨i, b, e, there, addr⟩
        · exact .inl free
        cases e
        cases at_.symm.trans there
        obtain ⟨type, same⟩ := addressed_type addr writes
        exact .inr (guards_known rfl type (show WritesFields a.operation by rw [same]; exact writes) rfl writer)
    obtain ⟨_, _, h⟩ := Then.ok h
    rcases h with ⟨_, _, _, ⟨_, bad⟩ | ⟨_, _, _, e⟩⟩ | ⟨_, _, _, e⟩
    · cases bad
    · cases e; exact known
    · cases e; exact known
  obtain ⟨_, _, ⟨_, read⟩ | ⟨_, ⟨_, bad⟩ | ⟨_, _, _, read⟩⟩⟩ := Then.ok read
  · exact attached rfl read
  · cases bad
  obtain ⟨_, _, read⟩ := Then.ok read
  exact attached rfl read

/-- What is known of the two messages holds of whichever the schema has. -/
theorem Typed.one {s rpc a b c d} (h : Typed s rpc a b) (k : Typed s rpc c d) : a = c ∧ b = d :=
  ⟨Option.some.inj (h.1.unique k.1),Option.some.inj (h.2.unique k.2)⟩

theorem local_watched {s available api svc required f mine rpc m} (ready : Ready s) (hs : svc ∈ s.services.val)
    (here : s.files.val[svc.file.val]? = some f) (loc : LocalResources s f.package (.Ok mine)) (hr : rpc ∈ svc.methods.val)
    (read : RpcMeaning s (MethodReaders s available api) svc required mine rpc (.Ok m)) : Watched s m := by
  obtain ⟨g, there, path, named, _, _, read⟩ := read
  cases there.symm.trans here
  have done (h : Resolved s f.package rpc path mine.val m) : Watched s m := by
    obtain ⟨rfl, input, output, a, b, law⟩ := h
    refine ⟨svc, hs, rpc, hr, f, here, named, fun _ => ⟨input, output, a, b⟩, fun i o t std r op inside fit w => ?_⟩
    obtain ⟨rfl, rfl⟩ := t.one ⟨a, b⟩
    exact law std r op (local_has ready loc inside) fit w
  have left {d e} (ne : d ≠ .Requirements) (h : Then (Unguarded s svc rpc mine) (fun _ => Residual path rpc d e) (.Ok m)) : Watched s m := by
    obtain ⟨_, checked, eq⟩ := Then.ok h
    cases eq
    exact ⟨svc, hs, rpc, hr, f, here, named, fun yes => (ne yes).elim, fun _ _ t std _ _ inside fit w =>
      .inl (checked.free here std t.2 (local_has ready loc inside) fit w)⟩
  obtain ⟨opt, _, read⟩ := Then.ok read
  cases opt with
  | none =>
    rcases read with ⟨_, bad⟩ | ⟨_, h⟩
    · cases bad
    · refine left ?_ h; nofun
  | some _ =>
    obtain ⟨_, _, read⟩ := Then.ok read
    obtain ⟨_, _, read⟩ := Then.ok read
    obtain ⟨_, _, read⟩ := Then.ok read
    rcases read with ⟨_, ⟨_, bad⟩ | ⟨_, read⟩⟩ | ⟨_, read⟩
    · cases bad
    · obtain ⟨_, _, read⟩ := Then.ok read
      obtain ⟨_, _, _, there, standard⟩ := Then.ok read
      cases there.symm.trans here
      exact done (standard_watched here standard)
    rcases read with ⟨_, ⟨_, bad⟩ | ⟨_, h⟩⟩ | ⟨_, ⟨_, ⟨_, bad⟩ | ⟨_, read⟩⟩ | ⟨_, bad⟩⟩
    · cases bad
    · refine left ?_ h; nofun
    · cases bad
    · exact done (explicit_watched here read)
    · cases bad

theorem imported_watched {p own available advisory entry m} (ready : Ready p.schema)
    (known : ∀ q ∈ own.val, ∃ package, DeclaredIn p.schema package q)
    (read : ImportedMethod p.schema (ReadImportsWith MethodReaders p own available) advisory entry (.Ok m))
    (needs : m.disposition ≠ .Unimplemented) (declared : advisory = true → m.disposition ≠ .Undeclared) : Watched p.schema m := by
  obtain ⟨⟨name, member⟩, split_, found, look, read⟩ := Then.ok read
  match found with
  | none => cases read
  | some svc =>
  obtain ⟨_ | rpc, lookup, read⟩ := read
  · cases read
  rcases read with ⟨_, e⟩ | ⟨_, read⟩
  · cases e; exact (needs rfl).elim
  obtain ⟨out, read, eq⟩ := read
  cases out
  case Err =>
    cases advisory <;> cases eq
    exact (declared rfl rfl).elim
  cases eq
  unfold ImportedDeclaration at read
  cases authz : entry.authz <;> rw [authz] at read
  · cases read
  have hs : svc ∈ p.schema.services.val := Scan.First.mem (P := fun svc : Service => svc.name = name) look
  have hr : rpc ∈ svc.methods.val := Scan.First.mem (P := fun rpc : Rpc => rpc.name = member) lookup
  have same : svc.name = name := look.1
  have rest : rpc.name = member := lookup.1
  have path : RpcPath svc.name rpc.name entry.method := by rw [same, rest]; exact split_.1
  obtain ⟨_, _, ⟨_, bad⟩ | ⟨_, read⟩⟩ := Then.ok read
  · cases bad
  obtain ⟨_, _, read⟩ := Then.ok read
  obtain ⟨_, _, read⟩ := Then.ok read
  rcases read with ⟨_, ⟨_, bad⟩ | ⟨_, h⟩⟩ | ⟨_, ⟨_, ⟨_, bad⟩ | ⟨_, read⟩⟩ | ⟨_, bad⟩⟩
  · cases bad
  · obtain ⟨_, checked, eq⟩ := Then.ok h
    cases eq
    obtain ⟨f, here, checked⟩ := checked
    obtain ⟨_, taken, checked⟩ := Then.ok checked
    refine ⟨svc, hs, rpc, hr, f, here, path, nofun, fun _ _ t std r op inside fit w => .inl ?_⟩
    rcases imported_has ready known taken inside fit.1 w with free | mem
    · exact free
    · exact checked.free here std t.2 mem fit w
  · cases bad
  · obtain ⟨f, here, read⟩ := read
    obtain ⟨_, taken, read⟩ := Then.ok read
    obtain ⟨named, input, output, a, b, law⟩ := explicit_watched here read
    refine ⟨svc, hs, rpc, hr, f, here, by rw [named]; exact path, fun _ => ⟨input, output, a, b⟩, fun i o t std r op inside fit w => ?_⟩
    obtain ⟨rfl, rfl⟩ := t.one ⟨a, b⟩
    rcases imported_has ready known taken inside fit.1 w with free | mem
    · exact .inl free
    · exact law std r op mem fit w
  · cases bad

/-- §4.5. Every method that is served knows the guards of every resource it writes as a standard method. A catalog that only advises
    keeps an RPC whose declaration it cannot read as undeclared, so there the undeclared ones are left out. -/
theorem catalog_watched {bytes service tags advisory lite c} (h : CatalogMeaning MethodReaders bytes service tags advisory lite (.Ok c)) :
    ∀ d ∈ c.methods.val, d.disposition ≠ .Unimplemented → (advisory = true → d.disposition ≠ .Undeclared) → Watched c.schema d := by
  have ready : Ready c.schema := (catalog_facts h).2.2.2.schema.linked
  obtain ⟨⟨p, own, known, methods⟩, interpret, final⟩ := Then.ok h
  obtain ⟨⟨_, ms, _, _⟩, guarded, interpret⟩ := Then.ok interpret
  obtain ⟨_, roster, eq⟩ := Then.ok interpret
  cases eq
  obtain ⟨_, loc, members, combined, _⟩ := unpack_guarded guarded
  obtain ⟨_, _, entries, localRead, resolved, _⟩ := roster_source roster
  obtain ⟨_, _, final⟩ := Then.ok final
  obtain ⟨_, ⟨_, _⟩ | ⟨_, bad⟩, final⟩ := Then.ok final
  case inr => cases bad
  obtain ⟨_, refs, final⟩ := Then.ok final
  obtain ⟨_, _, final⟩ := Then.ok final
  obtain ⟨_, ⟨_, _⟩ | ⟨_, bad⟩, eq⟩ := Then.ok final
  case inr => cases bad
  cases eq
  have ready : Ready p.schema := ready
  exact all_methods (fun adv _ _ _ _ _ _ _ known => (known adv rfl).elim) localRead resolved
    (fun _ hs _ _ here _ loc _ hr _ read _ _ => local_watched ready hs here loc hr read)
    (fun _ _ _ read => imported_watched ready (roster_declared (member_sources loc members) combined) read)

#print axioms catalog_watched
end AuthzProof.SchemaRules
