module
public import AuthzProof.Selection
public import AuthzProof.Text
public import AuthzProof.Expansion

/-! Local policy validation and the operation grammar (§§3.2–3.3, 3.7,
    4.2). The result predicates distinguish Rust refusals from failures of
    the translated computation and identify the first invalid list entry. -/
@[expose] public section
open Aeneas.Bounded authz
open AuthzProof.Expansion (Checked)
open core.slice.iter
namespace AuthzProof.Authoring

def AsciiLower (b : Std.U8) : Prop := 97 ≤ b.val ∧ b.val ≤ 122

def AsciiAlnum (b : Std.U8) : Prop :=
  AsciiLower b ∨ (65 ≤ b.val ∧ b.val ≤ 90) ∨ (48 ≤ b.val ∧ b.val ≤ 57)

/-- §4.2's ASCII `[a-z][A-Za-z0-9]*`, even on byte arrays that are not UTF-8. -/
def LowerCamel (label : name.Text) : Prop :=
  match label.val with
  | [] => False
  | first :: rest => AsciiLower first ∧ ∀ b ∈ rest, AsciiAlnum b

private theorem u8_le (a b : Std.U8) : a ≤ b ↔ a.val ≤ b.val := Iff.rfl

private theorem alnum_scan (bytes : List Std.U8) :
    ∃ b, descriptor.geometry.lower_camel_loop ⟨bytes⟩ = .ok b ∧
      (b = true ↔ ∀ x ∈ bytes, AsciiAlnum x) := by
  apply Scan.all descriptor.geometry.lower_camel_loop.body AsciiAlnum rfl _ bytes
  intro x rest
  simp only [descriptor.geometry.lower_camel_loop.body, IteratorSliceIter.next_cons, bind_ok,
    u8_le, Bool.false_eq_true, ite_false, ite_true]
  repeat' (first | (simp_all [AsciiAlnum, AsciiLower] <;> omega) | split)

theorem lower_camel_total (label : name.Text) :
    ∃ b, descriptor.geometry.lower_camel label = .ok b ∧ (b = true ↔ LowerCamel label) := by
  obtain ⟨bytes, fits⟩ := label
  cases bytes with
  | nil => exact ⟨false, rfl, by simp [LowerCamel]⟩
  | cons first rest =>
    let label : name.Text := ⟨first :: rest, fits⟩
    have head : Slice.index_usize label ⟨0, by decide⟩ = .ok first :=
      Slice.index_usize_of_lt label _ (by simp [label])
    obtain ⟨b, scan, spec⟩ := alnum_scan (first :: rest)
    change ∃ b, descriptor.geometry.lower_camel label = .ok b ∧ (b = true ↔ LowerCamel label)
    have run : descriptor.geometry.lower_camel label =
        if 97 ≤ first.val ∧ first.val ≤ 122 then .ok b else .ok false := by
      simp only [descriptor.geometry.lower_camel, textAsBytes, core.slice.Slice.is_empty, bind_ok,
        List.isEmpty_cons, Bool.false_eq_true, ite_false, head, u8_le, ite_true,
        core.slice.iter.into_iter_eq_ok, show label.val = first :: rest from rfl, scan]
      by_cases lo : 97 ≤ first.val <;> by_cases hi : first.val ≤ 122 <;> simp [lo, hi]
    by_cases good : AsciiLower first
    · have headOK : 97 ≤ first.val ∧ first.val ≤ 122 := good
      refine ⟨b, run.trans (ite_eq_left headOK), ?_⟩
      have alnum : AsciiAlnum first := .inl good
      simpa [LowerCamel, label, good, alnum] using spec
    · have headBad : ¬ (97 ≤ first.val ∧ first.val ≤ 122) := good
      exact ⟨false, run.trans (ite_eq_right headBad),
        by simp [LowerCamel, label, good]⟩

private theorem bool_result_iff {run : Result Bool} {p : Prop}
    (total : ∃ b, run = .ok b ∧ (b = true ↔ p)) (b : Bool) :
    run = .ok b ↔ (b = true ↔ p) := by
  obtain ⟨actual, exec, spec⟩ := total
  cases actual <;> cases b <;> simp_all

theorem lower_camel_iff (label : name.Text) (b : Bool) :
    descriptor.geometry.lower_camel label = .ok b ↔ (b = true ↔ LowerCamel label) :=
  bool_result_iff (lower_camel_total label) b

/-- The §4.2 service-name length bound, used only for constructing `/service`. -/
def ServiceBound (c : descriptor.Catalog) : Prop :=
  ∀ s, c.service = some s → s.val.length ≤ 253

/-- The local catalog accepts the wildcard, the reserved root type, and exact
    full spellings from its resource table. -/
def ValidResource (c : descriptor.Catalog) : policy.ResourceType → Prop
  | .Any => True
  | .Exact id =>
    (∃ s, c.service = some s ∧
      id.val = s.val ++ (Str.ofBytes [47, 115, 101, 114, 118, 105, 99, 101]).bytes.val) ∨
    (∃ resource ∈ c.resources.val, resource.resource_type = id)

def ResourceMeaning (c : descriptor.Catalog) (value : policy.ResourceType) : Checked Unit → Prop
  | .Ok _ => ValidResource c value
  | .Err reason => reason = .InvalidResourceType ∧ ¬ ValidResource c value

-- `Text::from` copies seven bytes, then `join` clones the service and
-- performs two amortized extensions on a Vec<u8>. In the growth branch,
-- RawVec's current capacity is smaller than the required length, and the
-- nonzero minimum is eight elements (see Aeneas.Bounded.Capacity).
-- Allocation success is a separate Rust runtime premise.
private theorem service_join_bounds {len : Nat} (bound : len ≤ 253) :
    len + 1 + 7 < UScalarTy.Usize.size ∧
      ∀ required ≤ len + 1 + 7, ∀ current, current < required →
        max 8 (max (2 * current) required) ≤ 9223372036854775807 := by
  refine ⟨?_, ?_⟩
  · change len + 1 + 7 < 18446744073709551616
    omega
  · intro required fits current grows
    simp only [Nat.max_le]
    omega

private theorem resource_scan (id : name.Text) (resources : List descriptor.Resource) :
    ∃ n reply, n ≤ resources.length + 1 ∧
      Runs (policy.expand.Catalog.resource_type_loop0.body id) ⟨resources⟩ n (.ok reply) ∧
      (match reply with
       | .Ok _ => ∃ r ∈ resources, r.resource_type = id
       | .Err reason => reason = .InvalidResourceType ∧
           ¬ ∃ r ∈ resources, r.resource_type = id) := by
  induction resources with
  | nil => exact ⟨1, .Err .InvalidResourceType, Nat.le_refl _, .done rfl, by simp⟩
  | cons resource rest ih =>
    by_cases found : resource.resource_type = id
    · exact ⟨1, .Ok (), by simp, .done (by
          simp [policy.expand.Catalog.resource_type_loop0.body, Lookup.equal, found]),
        resource, List.mem_cons_self, found⟩
    · obtain ⟨n, reply, bound, run, spec⟩ := ih
      have step : policy.expand.Catalog.resource_type_loop0.body id ⟨resource :: rest⟩ =
          .ok (.cont ⟨rest⟩) := by
        simp [policy.expand.Catalog.resource_type_loop0.body, Lookup.equal, found]
      refine ⟨n + 1, reply, Nat.succ_le_succ bound, .cont step run, ?_⟩
      cases reply <;> simpa [found] using spec

theorem resource_type_total (c : descriptor.Catalog) (bound : ServiceBound c)
    (value : policy.ResourceType) :
    ∃ r, policy.expand.Catalog.resource_type c value = .ok r ∧ ResourceMeaning c value r := by
  cases value with
  | Any => exact ⟨.Ok (), rfl, trivial⟩
  | Exact id =>
    obtain ⟨_, reply, budget, run, spec⟩ := resource_scan id c.resources.val
    have fromResources :
        policy.expand.Catalog.resource_type_loop0 ⟨c.resources.val⟩ id = .ok reply :=
      run.iterate_eq budget
    have fromResources' :
        policy.expand.Catalog.resource_type_loop1 ⟨c.resources.val⟩ id = .ok reply :=
      fromResources
    cases svc : c.service with
    | none =>
      refine ⟨reply, ?_, ?_⟩
      · simpa [policy.expand.Catalog.resource_type, svc] using fromResources
      · cases reply <;> simpa [ResourceMeaning, ValidResource, svc] using spec
    | some s =>
      let suffix := Str.ofBytes [115, 101, 114, 118, 105, 99, 101]
      have fromStr : name.Text.Insts.CoreConvertFromShared0Str.from
          (Str.ofBytes [115, 101, 114, 118, 105, 99, 101]) = .ok suffix.bytes := rfl
      have room : s.val.length + (Str.ofBytes [47]).bytes.val.length + suffix.bytes.val.length <
          UScalarTy.Usize.size := (service_join_bounds (bound s svc)).1
      obtain ⟨root, join, bytes⟩ := Text.join s (Str.ofBytes [47]) suffix.bytes room
      have rootSpelling : root.val =
          s.val ++ (Str.ofBytes [47, 115, 101, 114, 118, 105, 99, 101]).bytes.val := by
        rw [bytes, List.append_assoc]
        rfl
      have rootMatch : (∃ t, c.service = some t ∧
          id.val = t.val ++ (Str.ofBytes [47, 115, 101, 114, 118, 105, 99, 101]).bytes.val) ↔
          root = id := by
        simp only [svc, Option.some.injEq, exists_eq_left', ← rootSpelling]
        exact ⟨fun h => Slice.val_inj h.symm, fun h => congrArg Slice.val h.symm⟩
      by_cases found : root = id
      · exact ⟨.Ok (), by simp [policy.expand.Catalog.resource_type, svc, fromStr,
            join, Lookup.equal, found], .inl (rootMatch.mpr found)⟩
      · refine ⟨reply, ?_, ?_⟩
        · simp [policy.expand.Catalog.resource_type, svc, fromStr, join,
            Lookup.equal, found, fromResources']
        · cases reply <;> simpa [ResourceMeaning, ValidResource, rootMatch, found] using spec

private theorem resource_unique {c value a b} (ha : ResourceMeaning c value a)
    (hb : ResourceMeaning c value b) : a = b := by
  cases a <;> cases b <;> simp_all [ResourceMeaning]

private theorem result_iff {run : Result (Checked Unit)} {meaning : Checked Unit → Prop}
    (total : ∃ r, run = .ok r ∧ meaning r)
    (unique : ∀ {a b}, meaning a → meaning b → a = b) (r : Checked Unit) :
    run = .ok r ↔ meaning r := by
  obtain ⟨actual, exec, spec⟩ := total
  rw [exec, Result.ok.injEq]
  exact ⟨fun eq => eq ▸ spec, unique spec⟩

theorem resource_type_iff (c : descriptor.Catalog) (bound : ServiceBound c)
    (value : policy.ResourceType) (r : Checked Unit) :
    policy.expand.Catalog.resource_type c value = .ok r ↔ ResourceMeaning c value r :=
  result_iff (resource_type_total c bound value) resource_unique r

def Declared (c : descriptor.Catalog) (selector : policy.Selector) : Prop :=
  ∃ key ∈ c.keys.val, Selectors.Selects selector key.permission .Permit

theorem declares_total (c : descriptor.Catalog) (selector : policy.Selector) :
    ∃ b, policy.expand.Catalog.declares c selector = .ok b ∧
      (b = true ↔ Declared c selector) := by
  apply Scan.any (policy.expand.Catalog.declares_loop.body selector) _ rfl _ c.keys.val
  intro key rest
  obtain ⟨b, exec, spec⟩ := Selectors.selects textEquality selector key.permission .Permit
  simp only [policy.expand.Catalog.declares_loop.body, IteratorSliceIter.next_cons, bind_ok, exec]
  cases b
  · exact .inr ⟨fun h => Bool.false_ne_true (spec.mpr h), rfl⟩
  · exact .inl ⟨spec.mp rfl, rfl⟩

theorem declares_iff (c : descriptor.Catalog) (selector : policy.Selector) (b : Bool) :
    policy.expand.Catalog.declares c selector = .ok b ↔ (b = true ↔ Declared c selector) :=
  bool_result_iff (declares_total c selector) b

/-- Naming an operation selects it even when it is explicit-grant-only. -/
theorem operation_declared_iff (c : descriptor.Catalog) (resource : policy.ResourceType)
    (op : name.Text) :
    Declared c ⟨resource, .Operation op⟩ ↔
      ∃ key ∈ c.keys.val, Selectors.TypeMatches resource key.permission.resource_type ∧
        op = key.permission.operation := Iff.rfl

/-- For an error, the entry must be the first with any error, and the reason
    is that entry's reason. The Rust error value does not expose the entry. -/
def EntryListMeaning (invalid : α → policy.expand.PolicyError → Prop)
    (entries : List α) : Checked Unit → Prop
  | .Ok _ => ∀ entry ∈ entries, ¬ ∃ reason, invalid entry reason
  | .Err reason => ∃ entry, Scan.First (fun x => ∃ e, invalid x e) entries entry ∧
      invalid entry reason

theorem list_unique {invalid : α → policy.expand.PolicyError → Prop}
    (reasonUnique : ∀ {x a b}, invalid x a → invalid x b → a = b)
    {entries a b} (ha : EntryListMeaning invalid entries a)
    (hb : EntryListMeaning invalid entries b) : a = b := by
  cases a with
  | Ok a =>
    cases b with
    | Ok b => cases a; cases b; rfl
    | Err e =>
      obtain ⟨x, first, _⟩ := hb
      exact (ha _ first.mem first.1).elim
  | Err e =>
    obtain ⟨x, first, reason⟩ := ha
    cases b with
    | Ok _ => exact (hb _ first.mem first.1).elim
    | Err e' =>
      obtain ⟨y, earlier, reason'⟩ := hb
      cases first.unique earlier
      exact congrArg core.result.Result.Err (reasonUnique reason reason')

/-- Checks over an entry list use one iteration per entry, plus the
    final exhaustion test on successful input. A failure stops in its step. -/
theorem entry_scan (invalid : α → policy.expand.PolicyError → Prop)
    (body : Iter α → Result (ControlFlow (Iter α) (Checked Unit)))
    (empty : body ⟨[]⟩ = .ok (.done (.Ok ())))
    (step : ∀ x xs,
      (¬ (∃ e, invalid x e) ∧ body ⟨x :: xs⟩ = .ok (.cont ⟨xs⟩)) ∨
      (∃ e, invalid x e ∧ body ⟨x :: xs⟩ = .ok (.done (.Err e))))
    (entries : List α) :
    ∃ n r, n ≤ entries.length + 1 ∧ Runs body ⟨entries⟩ n (.ok r) ∧
      EntryListMeaning invalid entries r := by
  induction entries with
  | nil => exact ⟨1, .Ok (), Nat.le_refl _, .done empty, by simp [EntryListMeaning]⟩
  | cons x xs ih =>
    rcases step x xs with ⟨valid, more⟩ | ⟨e, bad, stop⟩
    · obtain ⟨n, r, fit, run, spec⟩ := ih
      refine ⟨n + 1, r, Nat.succ_le_succ fit, .cont more run, ?_⟩
      cases r with
      | Ok _ =>
        intro entry member
        rcases List.mem_cons.mp member with rfl | tail
        · exact valid
        · exact spec _ tail
      | Err _ => simpa [EntryListMeaning, Scan.First.cons, valid] using spec
    · exact ⟨1, .Err e, by simp, .done stop, x,
        Scan.First.cons.mpr (.inl ⟨rfl, e, bad⟩), bad⟩

def InvalidAction (c : descriptor.Catalog) (authoring : Bool) (selector : policy.Selector) : Prop :=
  match selector.action with
  | .Class _ => False
  | .Operation op => ¬ LowerCamel op ∨ (authoring = true ∧ ¬ Declared c selector)

/-- Type validation takes precedence over operation validation within one entry. -/
def SelectorError (c : descriptor.Catalog) (authoring : Bool) (selector : policy.Selector) :
    policy.expand.PolicyError → Prop
  | .InvalidResourceType => ¬ ValidResource c selector.resource
  | .InvalidOperation => ValidResource c selector.resource ∧ InvalidAction c authoring selector
  | _ => False

def SelectorMeaning (c : descriptor.Catalog) (selectors : Slice policy.Selector)
    (authoring : Bool) (result : Checked Unit) : Prop :=
  match selectors.val with
  | [] => result = .Err .EmptySelection
  | _ :: _ => EntryListMeaning (SelectorError c authoring) selectors.val result

theorem selector_error_unique {c authoring x a b} (ha : SelectorError c authoring x a)
    (hb : SelectorError c authoring x b) : a = b := by
  cases a <;> cases b <;> simp_all [SelectorError]

theorem selector (c : descriptor.Catalog) (bound : ServiceBound c)
    (authoring : Bool) (s : policy.Selector) :
    let answer := policy.expand.Catalog.selector c s authoring
    (¬ (∃ e, SelectorError c authoring s e) ∧ answer = .ok (.Ok ())) ∨
    (∃ e, SelectorError c authoring s e ∧ answer = .ok (.Err e)) := by
  obtain ⟨r, exec, spec⟩ := resource_type_total c bound s.resource
  simp only [policy.expand.Catalog.selector, bind_ok, exec]
  cases r with
  | Err e =>
    obtain ⟨rfl, bad⟩ := spec
    exact .inr ⟨.InvalidResourceType, bad, rfl⟩
  | Ok _ =>
    have typeOK : ValidResource c s.resource := spec
    cases action : s.action with
    | Class cls =>
      refine .inl ⟨?_, by simp [core.result.Result.Insts.CoreOpsTry.branch]⟩
      rintro ⟨e, bad⟩
      cases e <;> simp_all [SelectorError, InvalidAction]
    | Operation op =>
      obtain ⟨b, grammar, hb⟩ := lower_camel_total op
      obtain ⟨d, declares, hd⟩ := declares_total c s
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, grammar, declares]
      have noError (valid : ¬ InvalidAction c authoring s) :
          ¬ ∃ e, SelectorError c authoring s e := by
        rintro ⟨e, bad⟩
        cases e <;> simp_all [SelectorError]
      cases b <;> cases authoring <;> cases d
      all_goals
        first
        | exact .inl ⟨noError (by simp [InvalidAction, action, ← hb, ← hd]), rfl⟩
        | exact .inr ⟨.InvalidOperation, ⟨typeOK, by simp [InvalidAction, action, ← hb, ← hd]⟩, rfl⟩

private theorem selector_step (c : descriptor.Catalog) (bound : ServiceBound c)
    (authoring : Bool) (s : policy.Selector) (xs : List policy.Selector) :
    let body := policy.expand.Catalog.selectors_loop.body c authoring
    (¬ (∃ e, SelectorError c authoring s e) ∧ body ⟨s :: xs⟩ = .ok (.cont ⟨xs⟩)) ∨
    (∃ e, SelectorError c authoring s e ∧ body ⟨s :: xs⟩ = .ok (.done (.Err e))) := by
  simp only [policy.expand.Catalog.selectors_loop.body, IteratorSliceIter.next_cons, bind_ok]
  rcases selector c bound authoring s with ⟨good, ok⟩ | ⟨e, bad, err⟩
  · exact .inl ⟨good, by rw [ok]; rfl⟩
  · exact .inr ⟨e, bad, by rw [err]; rfl⟩

theorem selectors_total (c : descriptor.Catalog) (bound : ServiceBound c)
    (selectors : Slice policy.Selector) (authoring : Bool) :
    ∃ r, policy.expand.Catalog.selectors c selectors authoring = .ok r ∧
      SelectorMeaning c selectors authoring r := by
  obtain ⟨entries, fits⟩ := selectors
  cases entries with
  | nil => exact ⟨.Err .EmptySelection, rfl, rfl⟩
  | cons s xs =>
    obtain ⟨_, r, fit, run, spec⟩ := entry_scan (SelectorError c authoring)
      (policy.expand.Catalog.selectors_loop.body c authoring) rfl (selector_step c bound authoring)
      (s :: xs)
    exact ⟨r, run.iterate_eq fit, spec⟩

theorem selectors_iff (c : descriptor.Catalog) (bound : ServiceBound c)
    (selectors : Slice policy.Selector) (authoring : Bool) (r : Checked Unit) :
    policy.expand.Catalog.selectors c selectors authoring = .ok r ↔
      SelectorMeaning c selectors authoring r := by
  apply result_iff (selectors_total c bound selectors authoring) _ r
  intro a b ha hb
  cases entries : selectors.val with
  | nil =>
    simp only [SelectorMeaning, entries] at ha hb
    exact ha.trans hb.symm
  | cons s xs =>
    simp only [SelectorMeaning, entries] at ha hb
    exact list_unique (invalid := SelectorError c authoring) selector_error_unique ha hb

theorem validate_selectors (c : descriptor.Catalog) (bound : ServiceBound c)
    (selectors : Slice policy.Selector) :
    ∃ r, policy.expand.Catalog.validate_selectors c selectors = .ok r ∧
      SelectorMeaning c selectors true r :=
  selectors_total c bound selectors true

theorem validate_selectors_iff (c : descriptor.Catalog) (bound : ServiceBound c)
    (selectors : Slice policy.Selector) (r : Checked Unit) :
    policy.expand.Catalog.validate_selectors c selectors = .ok r ↔
      SelectorMeaning c selectors true r :=
  selectors_iff c bound selectors true r

/-- A syntactically valid operation missing from the selected types fails
    authoring, passes runtime validation, and selects no active key for
    either effect. -/
theorem unknown_operation (c : descriptor.Catalog) (bound : ServiceBound c)
    (resource : policy.ResourceType) (op : name.Text)
    (validType : ValidResource c resource) (spelling : LowerCamel op)
    (unknown : ¬ Declared c ⟨resource, .Operation op⟩) :
    let selector : policy.Selector := ⟨resource, .Operation op⟩
    let selectors : Slice policy.Selector := ⟨[selector], by change 1 < UScalarTy.Usize.size; decide⟩
    policy.expand.Catalog.selectors c selectors true = .ok (.Err .InvalidOperation) ∧
    policy.expand.Catalog.selectors c selectors false = .ok (.Ok ()) ∧
    ∀ k ∈ c.keys.val, ∀ effect, policy.Selector.selects selector k.permission effect = .ok false := by
  dsimp only
  refine ⟨(selectors_iff c bound _ true _).mpr ?_, (selectors_iff c bound _ false _).mpr ?_, ?_⟩
  · have invalid : SelectorError c true ⟨resource, .Operation op⟩ .InvalidOperation :=
      ⟨validType, .inr ⟨rfl, unknown⟩⟩
    exact ⟨_, Scan.First.cons.mpr (.inl ⟨rfl, .InvalidOperation, invalid⟩), invalid⟩
  · intro x member
    simp only [List.mem_singleton] at member
    subst x
    rintro ⟨e, error⟩
    cases e <;> simp_all [SelectorError, InvalidAction]
  · intro k member effect
    obtain ⟨b, exec, meaning⟩ := Selectors.selects textEquality
      ⟨resource, .Operation op⟩ k.permission effect
    cases b
    · exact exec
    · have localMatch := meaning.mp rfl
      exact (unknown ⟨k, member, localMatch⟩).elim

section

private def txt (bytes : List Nat) (length : bytes.length < UScalarTy.Usize.size := by decide)
    (byteRange : ∀ x ∈ bytes, x < 256 := by decide) : name.Text :=
  (Str.ofBytes bytes length byteRange).bytes

private def localService : name.Text := txt [97, 46, 105, 111] -- a.io
private def rootType : name.Text := txt [97, 46, 105, 111, 47, 115, 101, 114, 118, 105, 99, 101]
private def widgetType : name.Text := txt [97, 46, 105, 111, 47, 87, 105, 100, 103, 101, 116]
private def foreignWidget : name.Text := txt [98, 46, 105, 111, 47, 87, 105, 100, 103, 101, 116]
private def widget : descriptor.Resource :=
  ⟨txt [], localService, txt [87, 105, 100, 103, 101, 116], txt [110, 97, 109, 101], widgetType,
    txt [119, 105, 100, 103, 101, 116, 115], alloc.vec.Vec.new _⟩

private def expunge : name.Text := txt [101, 120, 112, 117, 110, 103, 101]
private def newOp : name.Text := txt [108, 105, 115, 116, 86, 50] -- listV2
private def badOp : name.Text := ⟨[⟨97, by decide⟩, ⟨255, by decide⟩], by decide⟩
private def expungeKey : descriptor.Key :=
  ⟨⟨txt [119, 105, 100, 103, 101, 116, 115, 46, 101, 120, 112, 117, 110, 103, 101],
    widgetType, expunge, .Delete, true⟩, alloc.vec.Vec.new _⟩

private def localCatalog : descriptor.Catalog :=
  ⟨some localService, ⟨[widget], by decide⟩, alloc.vec.Vec.new _, ⟨[expungeKey], by decide⟩,
    ⟨alloc.vec.Vec.new _, alloc.vec.Vec.new _, alloc.vec.Vec.new _, alloc.vec.Vec.new _,
      alloc.vec.Vec.new _⟩⟩

private def byName : policy.Selector := ⟨.Exact widgetType, .Operation expunge⟩
private def byClass : policy.Selector := ⟨.Exact widgetType, .Class .Delete⟩
private def future : policy.Selector := ⟨.Any, .Operation newOp⟩
private def badName : policy.Selector := ⟨.Exact widgetType, .Operation badOp⟩
private def badTypeAndName : policy.Selector := ⟨.Exact foreignWidget, .Operation badOp⟩

example : descriptor.geometry.lower_camel (txt []) = .ok false := rfl
example : descriptor.geometry.lower_camel (txt [97]) = .ok true := rfl
example : descriptor.geometry.lower_camel (txt [122, 65, 90, 48, 57]) = .ok true := rfl
example : descriptor.geometry.lower_camel (txt [65, 97]) = .ok false := rfl
example : descriptor.geometry.lower_camel (txt [48, 97]) = .ok false := rfl
example : descriptor.geometry.lower_camel (txt [97, 95]) = .ok false := rfl
example : descriptor.geometry.lower_camel badOp = .ok false := rfl

example : policy.expand.Catalog.resource_type localCatalog (.Exact rootType) = .ok (.Ok ()) := rfl
example : policy.expand.Catalog.resource_type { localCatalog with service := none }
    (.Exact widgetType) = .ok (.Ok ()) := rfl
example : policy.expand.Catalog.resource_type localCatalog (.Exact foreignWidget) =
    .ok (.Err .InvalidResourceType) := rfl
-- A foreign type is a valid ceiling entry, but not a valid local selector.
example : policy.expand.Ceiling.validate
    (.Restricted ⟨[⟨.Exact foreignWidget, .Read⟩], by decide⟩) =
    .ok (.Ok ()) := rfl

example : policy.expand.Catalog.declares localCatalog byName = .ok true := rfl
example : policy.expand.Catalog.declares localCatalog byClass = .ok false := rfl
example : policy.expand.Catalog.selectors localCatalog ⟨[byClass, byName], by decide⟩ true =
    .ok (.Ok ()) := rfl
example : policy.expand.Catalog.selectors localCatalog ⟨[], by decide⟩ true =
    .ok (.Err .EmptySelection) := rfl
example : policy.expand.Catalog.selectors localCatalog ⟨[future], by decide⟩ true =
    .ok (.Err .InvalidOperation) := rfl
example : policy.expand.Catalog.selectors localCatalog ⟨[future], by decide⟩ false =
    .ok (.Ok ()) := rfl
example : policy.expand.Catalog.selectors localCatalog
    ⟨[⟨.Exact rootType, .Operation expunge⟩], by decide⟩ true = .ok (.Err .InvalidOperation) := rfl
example : policy.expand.Catalog.selectors localCatalog ⟨[badName], by decide⟩ false =
    .ok (.Err .InvalidOperation) := rfl
example : policy.expand.Catalog.selectors localCatalog ⟨[badTypeAndName], by decide⟩ false =
    .ok (.Err .InvalidResourceType) := rfl
example : policy.expand.Catalog.selectors localCatalog ⟨[byName, badName, badTypeAndName], by decide⟩
    true = .ok (.Err .InvalidOperation) := rfl
example : policy.expand.Catalog.selectors localCatalog ⟨[byName, badTypeAndName, badName], by decide⟩
    true = .ok (.Err .InvalidResourceType) := rfl

private def maxServiceBytes : List Nat :=
  List.replicate 63 97 ++ [46] ++ List.replicate 63 98 ++ [46] ++
    List.replicate 63 99 ++ [46] ++ List.replicate 61 100

set_option maxRecDepth 4096 in
example : policy.expand.Catalog.resource_type
    { localCatalog with service := some (txt maxServiceBytes) }
    (.Exact (txt (maxServiceBytes ++ [47, 115, 101, 114, 118, 105, 99, 101]))) = .ok (.Ok ()) := rfl

#reduce descriptor.geometry.lower_camel badOp
#reduce policy.expand.Catalog.resource_type localCatalog (.Exact rootType)
#reduce policy.expand.Ceiling.validate (.Restricted ⟨[⟨.Exact foreignWidget, .Read⟩], by decide⟩)
#reduce policy.expand.Catalog.declares localCatalog byName
#reduce policy.expand.Catalog.selectors localCatalog ⟨[future], by decide⟩ true
#reduce policy.expand.Catalog.selectors localCatalog ⟨[future], by decide⟩ false

end

#print axioms descriptor.geometry.lower_camel
#print axioms policy.expand.Catalog.resource_type
#print axioms policy.expand.Catalog.declares
#print axioms policy.expand.Catalog.selectors
#print axioms lower_camel_total
#print axioms lower_camel_iff
#print axioms resource_type_total
#print axioms resource_type_iff
#print axioms declares_total
#print axioms declares_iff
#print axioms operation_declared_iff
#print axioms selector
#print axioms selectors_total
#print axioms selectors_iff
#print axioms unknown_operation

end AuthzProof.Authoring
