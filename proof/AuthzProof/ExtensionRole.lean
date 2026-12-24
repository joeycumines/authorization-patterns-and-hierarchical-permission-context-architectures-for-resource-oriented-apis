module
public import AuthzProof.OptionPayload

/-! §4.2. A role must have both the expected name and the expected
extendee/number. Either identity in isolation rules out any other use.
The optional role is absent only when neither is declared. -/
@[expose] public section
open Aeneas.Bounded authz descriptor
namespace AuthzProof.SchemaRules
open Gives

def CanImport (s : Schema) (i : Std.Usize) (name : Str) : Prop :=
  ∃ f, s.files.val[i.val]? = some f ∧ Visible s.files.val f false name

def ResolvedOption (s : Schema) (e : schema.Extension) (payload : Str) : Prop :=
  CanImport s e.file pb%"google/protobuf/descriptor.proto" ∧ Refers s e.file payload

def RoleEntry (s : Schema) (number : Std.U32) (target symbol payload : Str)
    (seen : Bool) (e : schema.Extension) : Ans Bool → Prop :=
  Pick (e.symbol = symbol ∨ (e.target = target ∧ e.field.number = number))
    (Pick (seen = false ∧ e.symbol = symbol ∧ Describes e number target payload false ∧
      e.field.delimited = false ∧ ResolvedOption s e payload) (Ok true) (Refuse .InvalidExtension))
    (Ok seen)

def OptionRole (s : Schema) (role : Str) (number : Std.U32) (target payload : Str) (optional : Bool) :
    Ans Bool → Prop :=
  Pick (50000 ≤ number.val ∧ number.val ≤ 99999)
    (Named s.extension_package role fun symbol =>
      Named s.extension_package payload fun message =>
      Goes (RoleEntry s number target symbol message)
        (fun seen => Pick (seen = true ∨ optional = true) (Ok seen) (Refuse .InvalidExtension))
        false s.extensions.val)
    (Refuse .InvalidExtension)

theorem imports_known_file {s : Schema} (linked : Linked s) {i : Std.Usize} (owner : i.val < s.files.val.length) (name : Str) {o}
    (at_ : NameTables.At (·.name) name s.files.val o) :
    (∃ k g, o = some k ∧ s.files.val[k.val]? = some g ∧ Visible s.files.val s.files.val[i.val] false g.name) ↔ CanImport s i name := by
  have here := List.getElem?_eq_getElem owner
  constructor
  · rintro ⟨k,g,rfl,eg,v⟩
    obtain ⟨x,ex,e⟩ := at_
    cases eg.symm.trans ex
    exact ⟨_,here,e ▸ v⟩
  · rintro ⟨f,ef,v⟩
    cases here.symm.trans ef
    obtain ⟨g,mem,e⟩ := List.mem_map.mp (visible_there linked (List.getElem_mem owner) v)
    cases o with
    | none => exact (at_ g mem e).elim
    | some k => obtain ⟨x,ex,e'⟩ := at_; exact ⟨k,x,rfl,ex,(show x.name = name from e').symm ▸ e ▸ v⟩

private theorem absent_payload {s : Schema} {payload} (e : schema.Extension)
    (look : Scan.Lookup (fun m => m.name = payload) s.messages.val none) :
    ¬ ResolvedOption s e payload := by
  rintro ⟨_,m,first,_⟩
  cases (first_iff look m).mp first

section
variable {s : Schema} {number : Std.U32} {target symbol payload : Str} {optional : Bool}
  {e : schema.Extension} {xs : List schema.Extension} {seen : Bool}

local notation "roleBody" => extensions.Schema.role_loop.body s.extension_package s.tags s.core_client
  s.files s.messages s.enums s.services s.extensions s.file_names s.symbols s.links s.annotators number target optional symbol payload

set_option maxHeartbeats 900000 in
theorem role_entry (linked : Linked s) (owner : e.file.val < s.files.val.length) :
    Gives (Turned Eq xs) (roleBody ⟨e :: xs⟩ seen) (RoleEntry s number target symbol payload seen e) := by
  unfold RoleEntry
  simp only [extensions.Schema.role_loop.body,core.slice.iter.IteratorSliceIter.next_cons,bind_ok,
    Lookup.equal,stringNe,eq_str,alloc.string.String.deref,alloc.string.String.as_str]
  by_cases named : e.symbol = symbol
  case neg =>
    by_cases ext : e.target = target <;> by_cases num : e.field.number = number <;>
      simp [named,ext,num,pick_true True.intro,pick_false id] <;>
      first | exact ret .on | exact ret (.err rfl)
  rw [pick_true (.inl named)]
  simp only [decide_eq_true named, Bool.not_true,Bool.false_eq_true,ite_true,ite_false]
  cases seen
  case true =>
    rw [pick_false (by simp)]
    exact ret (.err rfl)
  obtain ⟨b,eq,test⟩ := describes_known e number target payload false
  simp only [Bool.false_eq_true,ite_false,eq,bind_ok,true_and]
  cases b
  case false =>
    rw [pick_false (by simp [← test])]
    exact ret (.err rfl)
  have desc := test.mp rfl
  by_cases delim : e.field.delimited = true
  · rw [pick_false (by simp [delim])]
    simp only [delim,ite_true]
    exact ret (.err rfl)
  obtain ⟨m,found,look⟩ := Lookup.message s payload
  simp only [ite_true,ite_eq_right delim]
  refine known found ?_
  cases m with
  | none =>
    rw [pick_false (by simp [absent_payload e look])]
    exact ret (.err rfl)
  | some m =>
    obtain ⟨options,find,at_⟩ := NameTables.file_index linked.indexed pb%"google/protobuf/descriptor.proto"
    obtain ⟨metamodel,meq,membership⟩ := sees_known linked owner options fun k e => by
      subst e; obtain ⟨_,at_,_⟩ := at_; exact (List.getElem?_eq_some_iff.mp at_).1
    obtain ⟨imported,ieq,source⟩ := refers_known linked owner payload look
    have resolved : ResolvedOption s e payload ↔ metamodel = true ∧ imported = true :=
      and_congr ((membership.trans (imports_known_file linked owner _ at_)).symm) source.symm
    refine known find (known meq ?_)
    cases metamodel with
    | false =>
      rw [pick_false (by simp [resolved])]
      exact ret (.err rfl)
    | true =>
      refine known rfl (known rfl (known ieq ?_))
      cases imported with
      | false =>
        rw [pick_false (by simp [resolved])]
        exact ret (.err rfl)
      | true =>
        rw [pick_true ⟨named,desc,Bool.eq_false_iff.mpr delim,resolved.mpr ⟨rfl,rfl⟩⟩]
        exact ret .on
end

theorem role_gives {s : Schema} (linked : Linked s) (fits : FitsPackage s) (role number target payload optional)
    (rs : DescriptorSize.Short role) (ps : DescriptorSize.Short payload) :
    Gives Eq (extensions.Schema.role s role number target payload optional)
      (OptionRole s role number target payload optional) := by
  unfold extensions.Schema.role OptionRole
  by_cases low : number.val < 50000
  · rw [ite_eq_left (show number < (⟨50000,by decide⟩ : Std.U32) from low),pick_false (by omega)]
    exact refuses _
  rw [ite_eq_right (show ¬ number < (⟨50000,by decide⟩ : Std.U32) from low)]
  by_cases high : 99999 < number.val
  · rw [ite_eq_left (show number > (⟨99999,by decide⟩ : Std.U32) from high),pick_false (by omega)]
    exact refuses _
  rw [ite_eq_right (show ¬ number > (⟨99999,by decide⟩ : Std.U32) from high),pick_true (by omega)]
  refine known rfl (named_gives (qualified_room fits rs) fun symbol _ =>
    named_gives (qualified_room fits ps) fun message _ => ?_)
  refine each (body := fun x => extensions.Schema.role_loop.body s.extension_package s.tags s.core_client
    s.files s.messages s.enums s.services s.extensions s.file_names s.symbols s.links s.annotators number target optional symbol message x.1 x.2)
    (fun xs _ => ∀ e ∈ xs, e.file.val < s.files.val.length)
    (fun seen _ => ?_) (fun e xs seen all => ⟨role_entry linked (all e List.mem_cons_self),
      fun _ _ x hx => all x (List.mem_cons_of_mem _ hx)⟩)
    s.extensions.val false linked.placed.extensions
  cases seen <;> cases optional <;> simp only [Bool.false_eq_true,true_or,false_or,pick_true True.intro,pick_false id] <;>
    exact ret (.done rfl)

#print axioms role_gives
end AuthzProof.SchemaRules
