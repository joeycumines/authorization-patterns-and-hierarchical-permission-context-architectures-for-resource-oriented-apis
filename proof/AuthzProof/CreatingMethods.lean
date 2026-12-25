module
public import AuthzProof.CatalogMethodInputs

/-! §4.2. **A method that creates says where, once for each resource.** The shape of a BatchCreate reads each item's parent from the item's own
    request. Only a field of the call itself may name many parents, so no declaration makes an item's parent a wildcard. The type a method
    creates is one that the finished catalog knows. -/

@[expose] public section
open Aeneas.Bounded authz
set_option linter.deprecated.syntax false
set_option autoImplicit false

namespace AuthzProof.SchemaRules
open Gives Binder

/-- A service checks its own permissions under a type that ends in a small letter. No resource is declared with one. -/
def ResourceType (ty : Str) : Prop := ∀ api, ¬ RpcPath api pb%"service" ty

theorem after_last {α : Type} {c : α} {xs ys zs ws : List α} (h : xs ++ c :: ys = zs ++ c :: ws) (noY : c ∉ ys) (noW : c ∉ ws) : ys = ws := by
  rcases List.append_eq_append_iff.mp h with ⟨as, _, e⟩ | ⟨as, _, e⟩ <;> cases as with
  | nil => first | exact (List.cons.inj e).2 | exact (List.cons.inj e).2.symm
  | cons a as => first
    | exact (noY ((List.cons.inj e).2 ▸ List.mem_append_right _ List.mem_cons_self)).elim
    | exact (noW ((List.cons.inj e).2 ▸ List.mem_append_right _ List.mem_cons_self)).elim

theorem title_word {xs : List Std.U8} (h : Ceiling.Title xs) : Slash ∉ xs := by
  cases xs with
  | nil => exact nofun
  | cons b rest =>
    intro m
    rcases List.mem_cons.mp m with e | m
    · rw [← e] at h; exact absurd h.1.1 (by decide)
    · rcases h.2 _ m with ⟨no, _⟩ | ⟨no, _⟩ | ⟨no, _⟩ <;> exact absurd no (by decide)

theorem declared_type {m v required r} (h : ResourceDecl m v required (.Ok r)) : ResourceType r.resource_type := by
  obtain ⟨ty, _, parts, split, h⟩ := Then.ok h
  match parts with
  | [] | [_] | _ :: _ :: _ :: _ => cases h
  | [api, noun] =>
    rcases h with ⟨⟨_, title⟩, h⟩ | ⟨_, bad⟩
    case inr => cases bad
    obtain ⟨_, _, ⟨_, h⟩ | ⟨_, bad⟩⟩ := Then.ok h
    case inr => cases bad
    obtain ⟨_, _, ⟨_, bad⟩ | ⟨_, ⟨_, bad⟩ | ⟨_, h⟩⟩⟩ := Then.ok h
    · cases bad
    · cases bad
    obtain ⟨_, _, h⟩ := Then.ok h
    obtain ⟨_, done⟩ := Goes.finish h
    cases done
    intro own e
    change ty.bytes.val = _ at e
    -- What follows the last slash is one word of the two.
    have back := ((congrArg (List.intercalate [Slash]) split).trans (List.intercalate_splitOn Slash)).trans e
    simp only [List.map_cons, List.map_nil, NameFields.octets, List.intercalate_cons_cons, List.intercalate_singleton, List.append_assoc, List.singleton_append] at back
    have last : noun.bytes.val = (pb%"service").bytes.val := after_last back (title_word title) (by decide)
    rw [last] at title
    exact absurd title.1.2 (by decide)

/-- Following a path counts the repeated fields on it. -/
theorem follow_counts {s : Schema} {ps : List PathPart} {id : Str} {count : Nat} {f n} (h : Follow s ps id count (.Ok (f, n))) :
    n.val = count + (ps.filter (·.repeated)).length := by
  induction ps generalizing id count with
  | nil => cases h
  | cons p ps ih =>
    obtain ⟨_ | m, _, h⟩ := h
    · cases h
    obtain ⟨_ | c, _, h⟩ := h
    · cases h
    rcases h with ⟨_, h⟩ | ⟨_, bad⟩
    case inr => cases bad
    split at h
    · rename_i none_
      cases ps with
      | cons => cases none_
      | nil =>
        obtain ⟨_, e, same⟩ := h
        cases same
        rw [e]; cases yes : p.repeated <;> simp [yes]
    · rcases h with ⟨_, h⟩ | ⟨_, bad⟩
      case inr => cases bad
      cases ty : c.type_name <;> rw [ty] at h
      · cases h
      obtain ⟨_ | _, _, h⟩ := h
      · cases h
      rw [ih h]; cases yes : p.repeated <;> simp [yes] <;> omega

theorem item_parent_counts {s input f n} (h : ResolvePath s input pb%"requests[].parent" (.Ok (f, n))) : 1 ≤ n.val := by
  obtain ⟨_ | ps, read, h⟩ := h
  · cases h
  rw [follow_counts h, Nat.zero_add]
  rcases read with ⟨bad | bad, _⟩ | ⟨_, read⟩
  · exact absurd bad (by decide)
  · exact absurd bad (by decide)
  have kept {bs i acc out} (h : PathTail bs i acc (some out)) : ∃ rest, out.val = acc ++ rest := by
    generalize e : some out = o at h
    induction h with
    | bad | long => cases e
    | last _ _ _ eq => cases e; exact ⟨_, eq⟩
    | next _ _ _ _ ih => obtain ⟨rest, eq⟩ := ih e; exact ⟨_, eq.trans (List.append_assoc ..)⟩
  have dot : BeforeDot (pb%"requests[].parent").bytes.val 0 10 := ⟨by decide, by decide, .inr (by decide), fun k _ lt => by
    have : ∀ k : Fin 10, (pb%"requests[].parent").bytes.val[k.val]? ≠ some ⟨46, by decide⟩ := by decide
    exact this ⟨k, lt⟩⟩
  have many {j p} (piece : Piece (pb%"requests[].parent").bytes.val 0 j (some p)) : p.repeated = true := by
    obtain ⟨here, part⟩ := piece
    cases here.unique dot
    rcases part with ⟨_, ⟨_, _, _, e⟩ | ⟨_, e⟩⟩ | ⟨no, _⟩
    · cases e; rfl
    · cases e
    · exact (no ⟨by decide, by decide, by decide⟩).elim
  cases read with
  | last piece _ _ eq => rw [eq]; simp [many piece]
  | next piece _ _ more => obtain ⟨rest, eq⟩ := kept more; rw [eq]; simp [many piece]

theorem supplied_same {rs stated path parent n ref id p k} (h : Supplied rs stated path parent n ref (.Ok (id, p, k))) : n = k ∧ path = p := by
  rcases h with ⟨_, bad⟩ | ⟨_, h⟩
  · cases bad
  have checked (h : Then (RequiredType rs stated) (fun id => Ok (id, path, n)) (.Ok (id, p, k))) : n = k ∧ path = p := by
    obtain ⟨_, _, e⟩ := Then.ok h; cases e; exact ⟨rfl, rfl⟩
  unfold ResolveType at h
  rcases h with ⟨_, h⟩ | ⟨_, h⟩
  · cases ref with
    | none => cases h
    | some => cases h; exact ⟨rfl, rfl⟩
  · cases ref with
    | none => exact checked h
    | some =>
      rcases h with ⟨_, bad⟩ | ⟨_, h⟩
      · cases bad
      · exact checked h

/-- Where nothing says what a permission is checked on, it is no part of an item. -/
theorem default_near {s input stated rs id} (h : DefaultTarget s input stated rs (.Ok (id, pb%"requests[].parent"))) : False := by
  have named {path parent} (h : DefaultReference s input stated rs path parent (.Ok (id, pb%"requests[].parent"))) : path = pb%"requests[].parent" := by
    obtain ⟨_, _, h⟩ := Then.ok h
    obtain ⟨ref, _, h⟩ := Then.ok h
    unfold ResolveType at h
    rcases h with ⟨_, h⟩ | ⟨_, h⟩
    · cases ref with
      | none => cases h
      | some => cases h; rfl
    · cases ref with
      | none => obtain ⟨_, _, e⟩ := Then.ok h; cases e; rfl
      | some =>
        rcases h with ⟨_, bad⟩ | ⟨_, h⟩
        · cases bad
        · obtain ⟨_, _, e⟩ := Then.ok h; cases e; rfl
  rcases h with ⟨_, h⟩ | ⟨_, ⟨_, h⟩ | ⟨_, h⟩⟩
  · exact absurd (named h) (by decide)
  · exact absurd (named h) (by decide)
  generalize input.fields.val = cs at h
  induction cs with
  | nil =>
    rcases h with ⟨_, bad⟩ | ⟨_, h⟩
    · cases bad
    · obtain ⟨_, _, e⟩ := Then.ok h; cases e
  | cons c cs ih =>
    rcases h with ⟨_, h⟩ | ⟨_, h⟩
    case inr => exact ih h
    cases ty : c.type_name <;> rw [ty] at h
    · exact ih h
    obtain ⟨_ | r, _, h⟩ := h
    · exact ih h
    obtain ⟨_, _, path, _, h⟩ := Then.ok h
    obtain ⟨⟨_, n⟩, resolved, ⟨_, bad⟩ | ⟨none_, ⟨_, bad⟩ | ⟨_, ⟨_, bad⟩ | ⟨_, e⟩⟩⟩⟩ := Then.ok h
    · cases bad
    · cases bad
    · cases bad
    · cases e; exact none_ (item_parent_counts resolved)

/-- A permission bound to each item's parent belongs to the items, not to the call. -/
theorem parent_item {s rs api input rec req} (h : RequirementRule s rs api input rec (.Ok req))
    (item : req.binding.target = .Parent pb%"requests[].parent") : req.binding.per_item = true := by
  obtain ⟨_, _, h⟩ := Then.ok h
  obtain ⟨_, _, h⟩ := Then.ok h
  obtain ⟨_, _, ⟨_, h⟩ | ⟨_, bad⟩⟩ := Then.ok h
  case inr => cases bad
  obtain ⟨_, _, h⟩ := Then.ok h
  obtain ⟨_, _, h⟩ := Then.ok h
  obtain ⟨field, _, ⟨_, bad⟩ | ⟨_, h⟩⟩ := Then.ok h
  · cases bad
  have done {root op access vars stated} (h : TargetRequirement s input rs api rec access op vars stated field root (.Ok req)) : req.binding.per_item = true := by
    rcases h with ⟨_, bad⟩ | ⟨_, h⟩
    · cases bad
    obtain ⟨_, _, h⟩ := Then.ok h
    obtain ⟨⟨id, path, n⟩, found, h⟩ := Then.ok h
    obtain ⟨_, _, h⟩ := Then.ok (correlated_ok h)
    obtain ⟨_, _, h⟩ := Then.ok h
    obtain ⟨target, kind, h⟩ := Then.ok h
    obtain ⟨_, _, _, _, eq⟩ := Then.ok h
    cases eq
    change target = _ at item
    obtain ⟨some_, rfl⟩ : path.bytes.val ≠ [] ∧ path = pb%"requests[].parent" := by
      rcases kind with ⟨_, eq⟩ | ⟨some_, ⟨_, eq⟩ | ⟨_, h⟩⟩
      · cases eq; cases item
      · cases eq; cases item
      · obtain ⟨_, _, ⟨_, eq⟩ | ⟨_, eq⟩⟩ := Then.ok h <;> cases eq <;> cases item
        exact ⟨some_, rfl⟩
    have far {b} (h : DefaultPath s input stated b rs (.Ok (id, pb%"requests[].parent", n))) : False := by
      obtain ⟨⟨_, _⟩, first, last⟩ := Then.ok h
      have same : DefaultTarget s input stated rs (.Ok (id, pb%"requests[].parent")) := by
        rcases last with ⟨_, last⟩ | ⟨_, e⟩
        · obtain ⟨_, _, ⟨_, bad⟩ | ⟨_, e⟩⟩ := Then.ok last
          · cases bad
          · cases e; exact first
        · cases e; exact first
      exact default_near same
    rcases found with ⟨yes, h⟩ | ⟨no, ⟨_, h⟩ | ⟨_, h⟩⟩
    · obtain ⟨_, _, eq⟩ := Then.ok h; cases eq
    · exact (far h).elim
    · obtain ⟨⟨_, k⟩, resolved, ⟨_, bad⟩ | ⟨one, ⟨_, bad⟩ | ⟨_, h⟩⟩⟩ := Then.ok h
      · cases bad
      · cases bad
      obtain ⟨_, _, _, _, h⟩ := Then.ok h
      have : k = n ∧ field = pb%"requests[].parent" := supplied_same h
      obtain ⟨rfl, rfl⟩ := this
      have : k.val = 1 := Nat.le_antisymm (Nat.le_of_not_gt one) (item_parent_counts resolved)
      have : k = ⟨1, by decide⟩ := UScalar.val_inj this
      rw [ite_eq_right no]; exact decide_eq_true this
  rcases h with ⟨_, h⟩ | ⟨_, h⟩
  · obtain ⟨_, _, h⟩ := Then.ok h
    obtain ⟨_, _, h⟩ := Then.ok h
    exact done h
  · exact done h

/-- No field gives variables to a target that only items have. -/
theorem no_variables {rs : Vec descriptor.Requirement} {target vars} (items : ∀ r ∈ rs.val, r.binding.target = target → r.binding.per_item = true)
    (h : DeclaredVars rs target vars) : vars.val = [] := by
  suffices go : ∀ {v xs w}, Accumulates (IncludeVars target) v xs w → (∀ r ∈ xs, r.binding.target = target → r.binding.per_item = true) → v.val = [] → w.val = [] from
    go h items rfl
  intro v xs w h items start
  induction h with
  | nil => exact start
  | cons one _ ih =>
    refine ih (fun r mr => items r (List.mem_cons_of_mem _ mr)) ?_
    rcases one with ⟨⟨alone, same⟩, _⟩ | ⟨_, e⟩
    · rw [items _ List.mem_cons_self same] at alone; cases alone
    · rw [e]; exact start

/-- A method that creates says where: each item of a batch at one parent of its own, and the type is one a resource is declared with. -/
def Creates (m : descriptor.Method) : Prop := ∀ a, m.address = some a → a.operation = .Create ∨ a.operation = .BatchCreate →
  ResourceType a.resource_type ∧ (a.binding.per_item = true → a.binding.target = .Root ∨ a.binding.target = .Parent pb%"requests[].parent" ∧ a.binding.wildcard_variables.val = [])

theorem Creates.bare {m : descriptor.Method} (h : m.address = none) : Creates m := fun _ e => by rw [h] at e; cases e

/-- The shape of a creation, before anything declares variables for it. -/
theorem creating_shape {s input r op a} (h : AddressRule s input r op (.Ok a)) (creates : a.operation = .Create ∨ a.operation = .BatchCreate) :
    a.resource_type = r.resource_type ∧ a.binding.wildcard_variables.val = [] ∧
      (a.binding.per_item = true → a.binding.target = .Root ∨ a.binding.target = .Parent pb%"requests[].parent") := by
  have item {ps named} (h : CreateItem r ps named (.Ok a)) : a.resource_type = r.resource_type ∧ a.binding.wildcard_variables.val = [] ∧
      (a.binding.per_item = true → a.binding.target = .Root ∨ a.binding.target = .Parent pb%"requests[].parent") := by
    rcases h with ⟨_, e⟩ | ⟨_, e⟩ <;> cases e
    · exact ⟨rfl, rfl, fun _ => .inl rfl⟩
    · exact ⟨rfl, rfl, fun _ => .inr rfl⟩
  unfold AddressRule at h
  cases op <;> dsimp only at h
  case Create | List =>
    obtain ⟨_, _, h⟩ := h
    obtain ⟨_, _, e⟩ := Then.ok h
    cases e; exact ⟨rfl, rfl, nofun⟩
  case BatchCreate =>
    obtain ⟨_, _, h⟩ := h
    obtain ⟨_, _, h⟩ := Then.ok h
    obtain ⟨_, _, ⟨_, h⟩ | ⟨_, h⟩⟩ := Then.ok h
    · obtain ⟨_, _, h⟩ := Then.ok h
      obtain ⟨_, _, h⟩ := Then.ok h
      exact item h
    · exact item h
  case Get | Delete =>
    obtain ⟨_, _, h⟩ := Then.ok h
    obtain ⟨_, _, e⟩ := Then.ok h
    cases e; rcases creates with e | e <;> cases e
  case Update =>
    obtain ⟨_, _, h⟩ := Then.ok h
    obtain ⟨_, _, e⟩ := Then.ok h
    cases e; rcases creates with e | e <;> cases e
  case BatchGet | BatchDelete =>
    obtain ⟨_, _, e⟩ := Then.ok h
    cases e; rcases creates with e | e <;> cases e
  case BatchUpdate =>
    obtain ⟨_, _, h⟩ := Then.ok h
    obtain ⟨_, _, h⟩ := Then.ok h
    obtain ⟨_, _, h⟩ := Then.ok h
    obtain ⟨_, _, _, _, e⟩ := Then.ok h
    cases e; rcases creates with e | e <;> cases e

theorem standard_creates {s svc rpc rs path pkg opts m} (types : ∀ r ∈ rs.val, ResourceType r.resource_type)
    (read : StandardMethod (LayoutOf s svc rpc rs) s rpc path pkg opts rs (.Ok m)) : Creates m := by
  rcases read with ⟨_, read⟩ | ⟨_, bad⟩
  case inr => cases bad
  obtain ⟨_ | input, _, read⟩ := read
  · cases read
  obtain ⟨_ | output, _, read⟩ := read
  · cases read
  obtain ⟨found, matched, read⟩ := Then.ok read
  obtain ⟨⟨_, a⟩, rfl, ⟨_, bad⟩ | ⟨_, r, here, read⟩⟩ := Then.ok read
  · cases bad
  obtain ⟨_, _, _, _, here', _, addr⟩ := Identified.at matched
  cases here.symm.trans here'
  obtain ⟨vars, _, ⟨_, read⟩ | ⟨_, bad⟩⟩ := Then.ok read
  case inr => cases bad
  have finish (h : StandardRequirements (LayoutOf s svc rpc rs) s rpc path input output r a.operation (WithVariables a vars) vars (.Ok m)) : Creates m := by
    obtain ⟨_, _, h⟩ := h
    obtain ⟨_, _, _, _, h⟩ := Then.ok h
    obtain ⟨_, _, h⟩ := Then.ok h
    obtain ⟨_, _, e⟩ := Then.ok h
    cases e
    intro b e creates
    cases e
    obtain ⟨ty, none_, place⟩ := creating_shape addr creates
    refine ⟨ty ▸ types r (List.mem_of_getElem? here), fun per => (place per).imp_right fun parent => ⟨parent, ?_⟩⟩
    change a.binding.per_item = true at per
    change (if a.binding.per_item then a.binding.wildcard_variables else vars).val = []
    rw [ite_eq_left per]; exact none_
  obtain ⟨_, _, ⟨_, h⟩ | ⟨_, h⟩⟩ := Then.ok read
  · obtain ⟨_, _, h⟩ := Then.ok h; exact finish h
  · exact finish h

theorem explicit_creates {s available api svc rpc own path opts free m} (types : ∀ r ∈ own.val, ResourceType r.resource_type)
    (read : DeclaredMethod (Explicit s available api svc rpc own) s rpc path opts free (.Ok m)) : Creates m := by
  obtain ⟨_ | input, _, read⟩ := read
  · cases read
  obtain ⟨_ | output, _, read⟩ := read
  · cases read
  obtain ⟨records, _, ⟨_, bad⟩ | ⟨_, read⟩⟩ := Then.ok read
  · cases bad
  obtain ⟨rs, required, ⟨_, bad⟩ | ⟨_, read⟩⟩ := Then.ok read
  · cases bad
  have items : ∀ r ∈ rs.val, r.binding.target = .Parent pb%"requests[].parent" → r.binding.per_item = true := by
    refine Goes.keeps (fun _ (v : Vec descriptor.Requirement) => ∀ r ∈ v.val, r.binding.target = .Parent pb%"requests[].parent" → r.binding.per_item = true)
      (fun _ _ _ _ good step => ?_) (by simp) required
    obtain ⟨req, one, _, eq, same⟩ := Then.ok step
    cases same
    intro x mx
    rw [eq] at mx
    rcases List.mem_append.mp mx with old | last
    · exact good x old
    · cases List.mem_singleton.mp last; exact parent_item one
  have attached {base} (bare : base.address = none) (reqs : base.requirements = rs)
      (h : AttachDeclared (Explicit s available api svc rpc own) input output opts free base (.Ok m)) : Creates m := by
    obtain ⟨mid, shape, _, _, h⟩ := Then.ok h
    have here : Creates mid := by
      obtain ⟨_, _, ⟨_, found, matched, h⟩ | ⟨_, e⟩⟩ := shape
      case inr => cases e; exact .bare bare
      match found with
      | .Err _ => cases h
      | .Ok (.Err _) => cases h; exact .bare bare
      | .Ok (.Ok (i, a)) =>
        obtain ⟨r, at_, vars, declared, h⟩ := h
        obtain ⟨_, _, e⟩ := Then.ok h
        cases e
        obtain ⟨_, _, _, _, at', _, addr⟩ := Identified.at matched
        cases at_.symm.trans at'
        intro b e creates
        cases e
        obtain ⟨ty, _, place⟩ := creating_shape addr creates
        refine ⟨ty ▸ types r (List.mem_of_getElem? at_), fun per => ?_⟩
        rcases place per with root | parent
        · exact .inl root
        · exact .inr ⟨parent, no_variables (fun x mx same => items x (reqs ▸ mx) (same.trans parent)) declared⟩
    obtain ⟨_, _, h⟩ := Then.ok h
    rcases h with ⟨_, _, _, ⟨_, bad⟩ | ⟨_, _, _, e⟩⟩ | ⟨_, _, _, e⟩
    · cases bad
    · cases e; exact here
    · cases e; exact here
  obtain ⟨_, _, ⟨_, read⟩ | ⟨_, ⟨_, bad⟩ | ⟨_, _, _, read⟩⟩⟩ := Then.ok read
  · exact attached rfl rfl read
  · cases bad
  obtain ⟨_, _, read⟩ := Then.ok read
  exact attached rfl rfl read

/-! ### The created type is in the catalog -/

theorem inserted {v x w} (h : InsertName v x (.Ok w)) : x ∈ w.val ∧ ∀ y ∈ v.val, y ∈ w.val := by
  rcases h with ⟨old, e⟩ | ⟨_, _, eq, e⟩ <;> cases e
  · exact ⟨old, fun _ => id⟩
  · rw [eq]; exact ⟨List.mem_append_right _ List.mem_cons_self, fun _ => List.mem_append_left _⟩

theorem kept_on {α σ : Type} {step : σ → α → Ans σ → Prop} {R : σ → σ → Prop} (refl : ∀ s, R s s) (trans : ∀ {a b c}, R a b → R b c → R a c)
    (one : ∀ {s x t}, step s x (.Ok t) → R s t) {s xs t} (h : Goes step Ok s xs (.Ok t)) :
    R s t ∧ ∀ x ∈ xs, ∃ a b, step a x (.Ok b) ∧ R b t := by
  generalize e : (core.result.Result.Ok t : Ans σ) = r at h
  induction h with
  | nil h => cases h; cases e; exact ⟨refl _, nofun⟩
  | err _ => cases e
  | on h _ ih =>
    obtain ⟨on, all⟩ := ih e
    refine ⟨trans (one h) on, fun x mx => ?_⟩
    rcases List.mem_cons.mp mx with rfl | mx
    · exact ⟨_, _, h, on⟩
    · exact all x mx

/-- Every type a method's address has is among the names the catalog must know. -/
theorem address_mentioned {ms : MethodList} {names} (h : ReferenceNames ms (.Ok names)) {m} (mm : m ∈ ms.val) {a} (at_ : m.address = some a) :
    a.resource_type ∈ names.val := by
  let R := fun (v w : Vec Str) => ∀ y ∈ v.val, y ∈ w.val
  have refl (v) : R v v := fun _ => id
  have trans {a b c} (h : R a b) (g : R b c) : R a c := fun y m => g y (h y m)
  have address {m v w} (h : AddressType m v (.Ok w)) : R v w ∧ ∀ a, m.address = some a → a.resource_type ∈ w.val := by
    unfold AddressType at h
    cases e : m.address <;> rw [e] at h
    · cases h; exact ⟨refl _, nofun⟩
    · obtain ⟨new, old⟩ := inserted h; exact ⟨old, fun _ e => by cases e; exact new⟩
  have one {v m w} (h : Mentions v m (.Ok w)) : R v w ∧ ∀ a, m.address = some a → a.resource_type ∈ w.val := by
    obtain ⟨x, needs, h⟩ := Then.ok h
    obtain ⟨y, filter, last⟩ := Then.ok h
    have first := (kept_on (R := R) refl trans (fun h => (inserted h).2) needs).1
    have second : R x y := by
      unfold FilterType at filter
      cases e : m.item_filter <;> rw [e] at filter
      · cases filter; exact refl _
      · exact (inserted filter).2
    have third := address last
    exact ⟨trans (trans first second) third.1, third.2⟩
  obtain ⟨_, all⟩ := kept_on (R := R) refl trans (fun h => (one h).1) h
  obtain ⟨_, _, step, on⟩ := all m mm
  exact on _ ((one step).2 a at_)

/-- A name the catalog must know is one of its resources, or the service's own. -/
theorem referenced_known {available reserved own} {names : List Str} {out} (h : Goes (Reference available reserved) Ok own names (.Ok out)) {id} (mi : id ∈ names) :
    reserved = some id ∨ ∃ r ∈ out.val, r.resource_type = id := by
  let R := fun (v w : Vec Resource) => ∀ y ∈ v.val, y ∈ w.val
  have one {v x w} (h : Reference available reserved v x (.Ok w)) : R v w ∧ (reserved = some x ∨ ∃ r ∈ w.val, r.resource_type = x) := by
    rcases h with ⟨yes, e⟩ | ⟨_, _ | r, found, h⟩
    · cases e; exact ⟨fun _ m => m, .inl yes⟩
    · cases h
    have type : r.resource_type = x := found.1
    rcases h with ⟨⟨y, my, same⟩, e⟩ | ⟨_, ⟨_, bad⟩ | ⟨_, h⟩⟩
    · cases e; exact ⟨fun _ m => m, .inr ⟨y, my, same.trans type⟩⟩
    · cases bad
    · obtain ⟨_, _, _, eq, e⟩ := Then.ok h
      cases e
      rw [show R v w = ∀ y ∈ v.val, y ∈ w.val from rfl, eq]
      exact ⟨fun _ => List.mem_append_left _, .inr ⟨r, List.mem_append_right _ List.mem_cons_self, type⟩⟩
  obtain ⟨_, all⟩ := kept_on (R := R) (fun _ _ m => m) (fun h g y m => g y (h y m)) (fun h => (one h).1) h
  obtain ⟨_, _, step, on⟩ := all id mi
  exact (one step).2.imp_right fun ⟨r, mr, e⟩ => ⟨r, on r mr, e⟩

/-- **A method that creates says where, and the catalog knows what.** -/
theorem catalog_creates {bytes service tags advisory lite c} (h : CatalogMeaning MethodReaders bytes service tags advisory lite (.Ok c)) :
    ∀ d ∈ c.methods.val, Creates d ∧ ∀ a, d.address = some a → a.operation = .Create ∨ a.operation = .BatchCreate →
      ∃ r ∈ c.resources.val, r.resource_type = a.resource_type := by
  obtain ⟨⟨p, own, available, methods⟩, interpret, final⟩ := Then.ok h
  obtain ⟨⟨_, ms, _, _⟩, guarded, interpret⟩ := Then.ok interpret
  obtain ⟨_, roster, eq⟩ := Then.ok interpret
  cases eq
  obtain ⟨_, loc, members, combined, _⟩ := unpack_guarded guarded
  obtain ⟨_, _, entries, localRead, resolved⟩ := unpack_roster roster
  obtain ⟨_, _, final⟩ := Then.ok final
  obtain ⟨_, ⟨_, _⟩ | ⟨_, bad⟩, final⟩ := Then.ok final
  case inr => cases bad
  obtain ⟨_, refs, final⟩ := Then.ok final
  obtain ⟨_, _, final⟩ := Then.ok final
  obtain ⟨_, ⟨_, _⟩ | ⟨_, bad⟩, eq⟩ := Then.ok final
  case inr => cases bad
  cases eq
  have types : ∀ r ∈ own.val, ResourceType r.resource_type := combined_resources_all declared_type (member_sources loc members) combined
  have all : ∀ d ∈ methods.val, Creates d := all_methods (fun _ _ _ => .bare rfl) localRead resolved
    (fun _ _ _ _ _ _ loc _ _ _ read => by
      obtain ⟨_, _, _, _, _, _, read⟩ := read
      obtain ⟨opt, _, read⟩ := Then.ok read
      cases opt with
      | none =>
        rcases read with ⟨_, bad⟩ | ⟨_, done⟩
        · cases bad
        · cases after_check done; exact .bare rfl
      | some _ =>
        obtain ⟨_, _, read⟩ := Then.ok read
        obtain ⟨_, _, read⟩ := Then.ok read
        obtain ⟨_, _, read⟩ := Then.ok read
        rcases read with ⟨_, ⟨_, bad⟩ | ⟨_, read⟩⟩ | ⟨_, read⟩
        · cases bad
        · obtain ⟨_, _, read⟩ := Then.ok read
          obtain ⟨_, _, _, _, standard⟩ := Then.ok read
          exact standard_creates (local_resources_all declared_type loc) standard
        rcases read with ⟨_, ⟨_, bad⟩ | ⟨_, done⟩⟩ | ⟨_, ⟨_, ⟨_, bad⟩ | ⟨_, done⟩⟩ | ⟨_, bad⟩⟩
        · cases bad
        · cases after_check done; exact .bare rfl
        · cases bad
        · exact explicit_creates (local_resources_all declared_type loc) done
        · cases bad)
    (fun entry _ _ read => by
      obtain ⟨⟨_, _⟩, _, _ | _, _, read⟩ := Then.ok read
      · cases read
      obtain ⟨_ | rpc, _, read⟩ := read
      · cases read
      rcases read with ⟨_, done⟩ | ⟨_, read⟩
      · cases done; exact .bare rfl
      obtain ⟨out, read, eq⟩ := read
      cases out
      case Err => cases advisory <;> cases eq; exact .bare rfl
      cases eq
      unfold ImportedDeclaration at read
      cases authz : entry.authz <;> rw [authz] at read
      · cases read
      obtain ⟨_, _, ⟨_, bad⟩ | ⟨_, read⟩⟩ := Then.ok read
      · cases bad
      obtain ⟨_, _, read⟩ := Then.ok read
      obtain ⟨_, _, read⟩ := Then.ok read
      rcases read with ⟨_, ⟨_, bad⟩ | ⟨_, done⟩⟩ | ⟨_, ⟨_, ⟨_, bad⟩ | ⟨_, done⟩⟩ | ⟨_, bad⟩⟩
      · cases bad
      · cases after_check done; exact .bare rfl
      · cases bad
      · obtain ⟨_, _, done⟩ := done
        obtain ⟨_, roster, done⟩ := Then.ok done
        exact explicit_creates (roster.all types fun _ _ _ _ _ read => declared_type read) done
      · cases bad)
  intro d md
  refine ⟨all d md, fun a at_ creates => ?_⟩
  obtain ⟨_, names, reserved, own_, known⟩ := Then.ok refs
  rcases referenced_known known (address_mentioned names md at_) with yes | known
  · unfold ReservedType at own_
    split at own_
    · rw [own_] at yes; cases yes
    · obtain ⟨_, path, e⟩ := own_
      rw [e] at yes; cases yes
      exact (((all d md) a at_ creates).1 _ path).elim
  · exact known

#print axioms catalog_creates
end AuthzProof.SchemaRules
