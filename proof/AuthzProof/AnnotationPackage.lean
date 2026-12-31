module
public import AuthzProof.ServiceIndex
public import AuthzProof.OptionReads

/-! §4.2. A tag identifies an extension only within its extendee. The
package comes from the first matching declaration's *file*, not the
requested service, its logical API or an asserted host package. Later
checks reject ambiguity in the selected family. -/
@[expose] public section
open Aeneas.Bounded authz descriptor
namespace AuthzProof.SchemaRules
open Gives

def methodOptions := Str.ofBytes
  [103,111,111,103,108,101,46,112,114,111,116,111,98,117,102,46,77,101,116,104,111,100,79,112,116,105,111,110,115]

def MethodTag (s : Schema) (e : schema.Extension) : Prop :=
  e.field.number = s.tags.method ∧ e.target = methodOptions

def Owner (s : Schema) (xs : List schema.Extension) : Ans Str → Prop
  | .Ok p => ∃ e, Scan.First (MethodTag s) xs e ∧
      ∃ f, s.files.val[e.file.val]? = some f ∧ f.package = p
  | .Err err => err = .InvalidExtension ∧ ∀ e ∈ xs, ¬ MethodTag s e

private theorem owner_cons {s xs e} (no : ¬ MethodTag s e) (r) :
    Owner s (e :: xs) r ↔ Owner s xs r := by
  cases r <;> simp [Owner, Scan.First.cons, no]

private theorem owner_hit {s xs e f} (yes : MethodTag s e)
    (atFile : s.files.val[e.file.val]? = some f) (r) :
    Owner s (e :: xs) r ↔ r = .Ok f.package := by
  cases r <;> simp [Owner, Scan.First.cons, yes, atFile,eq_comm]

private theorem owner_walk (s : Schema) (xs : List schema.Extension)
    (placed : ∀ e ∈ xs, e.file.val < s.files.val.length) :
    ∃ n r, n ≤ xs.length + 1 ∧
      Runs (extensions.Schema.annotation_package_loop.body s.tags s.files) ⟨xs⟩ n (.ok r) ∧
      ∀ a, Owner s xs a ↔ a = r := by
  induction xs with
  | nil =>
    refine ⟨1,.Err .InvalidExtension, Nat.le_refl _,.done rfl,?_⟩
    intro a
    cases a <;> simp [Owner,Scan.First]
  | cons e xs ih =>
    have same (a : Str) : Str.eq a methodOptions = .ok (decide (a = methodOptions)) :=
      textEquality a methodOptions
    by_cases tag : MethodTag s e
    · obtain ⟨number,target⟩ := tag
      have lt := placed e List.mem_cons_self
      refine ⟨1,.Ok s.files.val[e.file.val].package,by simp,.done ?_,
        owner_hit ⟨number,target⟩ (List.getElem?_eq_getElem lt)⟩
      simp only [extensions.Schema.annotation_package_loop.body,core.slice.iter.IteratorSliceIter.next_cons,
        number,ite_true,alloc.string.String.as_str,bind_ok,target, ShapeBound.index_eq _ _ lt,textClone]
      rfl
    obtain ⟨n,r,le,run,spec⟩ := ih (fun x h => placed _ (List.mem_cons_of_mem _ h))
    refine ⟨n+1,r,Nat.succ_le_succ le,.cont ?_ run, fun a => (owner_cons tag a).trans (spec a)⟩
    by_cases num : e.field.number = s.tags.method
    · have different : e.target ≠ methodOptions := fun eq => tag ⟨num,eq⟩
      have notEqual := (same e.target).trans (congrArg Result.ok (decide_eq_false different))
      unfold methodOptions at notEqual
      simp [extensions.Schema.annotation_package_loop.body,num,alloc.string.String.as_str,notEqual]
    · simp [extensions.Schema.annotation_package_loop.body,num]

theorem owner_gives {s : Schema} (linked : Linked s) :
    Gives Eq (extensions.Schema.annotation_package s) (Owner s s.extensions.val) := by
  obtain ⟨_,r,room,run,h⟩ := owner_walk s s.extensions.val linked.placed.extensions
  exact ⟨r,r,run.iterate_eq room,rfl,h⟩

theorem owner_size {s : Schema} (linked : Linked s) {p} (h : Owner s s.extensions.val (.Ok p)) :
    p.bytes.val.length ≤ 16777216 := by
  obtain ⟨_,_,f,here,rfl⟩ := h
  exact (linked.sound f (List.mem_of_getElem? here)).2.2.2.1

/-- What the tables and links tell does not depend on how the catalog is read. -/
theorem configure_linked {s : Schema} (h : Linked s) (p : Str) (advice : Bool) (a : extensions.Annotators) :
    Linked {s with extension_package := p,core_client := advice,annotators := a} :=
  ⟨⟨h.wide.files,h.wide.messages,h.wide.enums,h.wide.services,h.wide.extensions⟩,h.few,
    h.complete,h.sound,⟨h.placed.messages,h.placed.services,h.placed.extensions,h.placed.enums⟩,
    ⟨h.indexed.files,h.indexed.symbols⟩,h.linking⟩

/-- `Schema.configure` spelled out in place, where the reader passes on its refusal. -/
theorem configured {β : Type} (s : Schema) (k : Ans Unit × Schema → Result (Ans β)) (off : ∀ e s', k (.Err e, s') = .ok (.Err e)) :
    (extensions.Schema.configure s >>= k) = (do
      let r ← extensions.Schema.annotation_package s
      match ← core.result.Result.Insts.CoreOpsTry.branch r with
      | .Continue p =>
        let r ← extensions.Schema.check_extensions { s with extension_package := p }
        match ← core.result.Result.Insts.CoreOpsTry.branch r with
        | .Continue _ =>
          let a ← extensions.Schema.find_annotators { s with extension_package := p }
          k (.Ok (), { s with extension_package := p, annotators := a })
        | .Break (.Err e) => .ok (.Err e)
        | .Break (.Ok n) => nomatch n
      | .Break (.Err e) => .ok (.Err e)
      | .Break (.Ok n) => nomatch n) := by
  unfold extensions.Schema.configure
  cases extensions.Schema.annotation_package s with
  | fail _ | exhausted => rfl
  | ok r =>
    cases r with
    | Err e => exact off e _
    | Ok p =>
      simp only [bind_ok, core.result.Result.Insts.CoreOpsTry.branch]
      cases extensions.Schema.check_extensions { s with extension_package := p } with
      | fail _ | exhausted => rfl
      | ok r =>
        cases r with
        | Err e => exact off e _
        | Ok _ => cases extensions.Schema.find_annotators { s with extension_package := p } <;> rfl

/-- Service selection precedes tag resolution even for an invalid family.
The captured index names the first exact protobuf-symbol match. -/
def Located (bytes : Slice Std.U8) (service : Str) (tags : extensions.AuthzExtensions) (coreClient : Bool) :
    Ans (Schema × Std.Usize) → Prop :=
  Then (Declares bytes tags) fun s a =>
    ∃ i, CatalogInterpret.ServiceIndexMeaning s service i ∧
      match i with
      | none => Refuse .MissingService a
      | some j => Then (Owner s s.extensions.val)
          (fun p => Ok ({s with extension_package := p,core_client := coreClient}, j)) a

theorem located_facts {bytes service tags coreClient s j}
    (h : Located bytes service tags coreClient (.Ok (s,j))) :
    Linked s ∧ j.val < s.services.val.length ∧ s.services.val[j.val]?.map (·.name) = some service ∧
    s.extension_package.bytes.val.length ≤ 16777216 := by
  obtain ⟨raw,decl,idx,pos,rest⟩ := Then.ok h
  cases idx with
  | none => cases rest
  | some idx =>
    obtain ⟨p,owner,eq⟩ := Then.ok rest
    cases eq
    obtain ⟨lt,atIndex,_⟩ := pos
    have linked := declared_linked decl
    exact ⟨configure_linked linked p coreClient raw.annotators,lt,by
      dsimp; rw [List.getElem?_eq_getElem lt]; simp [atIndex],owner_size linked owner⟩

/-- The early refusals of both the server and advisory interpreters,
    on arbitrary descriptor bytes and any choice of private numbers. -/
theorem read_located (bytes service tags advisory coreClient) :
    PrefixOf (register.Catalog.read bytes service tags advisory coreClient)
      (Located bytes service tags coreClient) := by
  unfold register.Catalog.read Located
  refine prefix_then (decode_gives bytes tags) (fun s decl => ?_) (fun _ => rfl)
  have linked := declared_linked decl
  obtain ⟨i,hi,spec⟩ := CatalogInterpret.service_index_meaning s service
  simp only [alloc.string.String.from_str, alloc.string.String.deref, alloc.string.String.as_str, bind_ok, hi]
  have unique : ∀ j, CatalogInterpret.ServiceIndexMeaning s service j ↔ j = i :=
    fun j => ⟨fun h => selection_unique h spec, fun h => h.symm ▸ spec⟩
  conv => arg 2; simp only [unique,exists_eq_left]
  cases i with
  | none => exact ⟨.Err .MissingService,fun _ => Iff.rfl,fun _ h => by cases h; rfl⟩
  | some j =>
    have owner : Gives Eq (extensions.Schema.annotation_package {s with core_client := coreClient})
        (Owner s s.extensions.val) := owner_gives (s := s) linked
    dsimp only
    rw [configured _ _ fun _ _ => rfl]
    refine prefix_then owner (fun p _ => ?_) (fun _ => rfl)
    exact ⟨_,fun _ => Iff.rfl,fun _ h => by cases h⟩

#print axioms owner_gives
#print axioms read_located
end AuthzProof.SchemaRules
