module
public import AuthzProof.OptionPayload

/-! §4.2. A role must have both the expected name and the expected
extendee/number. Either identity in isolation rules out any other use.
The optional role is absent only when neither is declared. -/
@[expose] public section
open Aeneas.Bounded authz descriptor
namespace AuthzProof.SchemaRules
open Gives

def Describes (e : schema.Extension) (number : Std.U32) (target payload : Str) (many : Bool) : Prop :=
  e.field.type_name = some payload ∧ e.field.number = number ∧ e.target = target ∧
    e.field.kind = Kind 11 ∧ e.field.repeated = many

theorem describes_known (e : schema.Extension) (number target payload many) :
    ∃ b, schema.Extension.describes e number target payload many = .ok b ∧
      (b = true ↔ Describes e number target payload many) := by
  unfold schema.Extension.describes Describes
  cases e.field.type_name with
  | none => exact ⟨false,rfl,by simp⟩
  | some t =>
    by_cases num : e.field.number = number <;> by_cases ext : e.target = target <;>
      by_cases kind : e.field.kind = Kind 11 <;> by_cases rep : e.field.repeated = many <;>
      simp [eq_str,eq_slice,num,ext,kind,rep,show Kind 11 = ⟨11,by decide⟩ from rfl] <;>
      simp_all [Kind]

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

theorem resolved_option {s : Schema} {e : schema.Extension} {payload : Str}
    {seen : Vec Str} {m : schema.Message}
    (owner : e.file.val < s.files.val.length)
    (vis : ∀ n, n ∈ seen.val ↔ Visible s.files.val s.files.val[e.file.val] false n)
    (placed : m.file.val < s.files.val.length)
    (lookup : Scan.Lookup (fun m => m.name = payload) s.messages.val (some m)) :
    ResolvedOption s e payload ↔
      pb%"google/protobuf/descriptor.proto" ∈ seen.val ∧ s.files.val[m.file.val].name ∈ seen.val := by
  rw [ResolvedOption,refers_some lookup (List.getElem?_eq_getElem owner)
    (List.getElem?_eq_getElem placed),vis,vis]
  simp [CanImport,List.getElem?_eq_getElem owner]

private theorem absent_payload {s : Schema} {payload} (e : schema.Extension)
    (look : Scan.Lookup (fun m => m.name = payload) s.messages.val none) :
    ¬ ResolvedOption s e payload := by
  rintro ⟨_,m,first,_⟩
  cases (first_iff look m).mp first

section
variable {s : Schema} {number : Std.U32} {target symbol payload : Str} {optional : Bool}
  {e : schema.Extension} {xs : List schema.Extension} {seen : Bool}

local notation "roleBody" => extensions.Schema.role_loop.body s.extension_package s.tags s.core_client
  s.files s.messages s.enums s.services s.extensions number target optional symbol payload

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
    obtain ⟨files,run,vis⟩ := direct_visibility linked owner
    have placed := linked.placed.messages m ((first_iff look m).mpr rfl).mem
    obtain ⟨metamodel,meq,membership⟩ := imported_known files pb%"google/protobuf/descriptor.proto"
    obtain ⟨imported,ieq,source⟩ := imported_known files s.files.val[m.file.val].name
    have resolved := resolved_option (e := e) owner vis placed look
    rw [← membership,← source] at resolved
    have continuation : schema.imports.Schema.visible
        { extension_package := s.extension_package, tags := s.tags, core_client := s.core_client,
          files := s.files, messages := s.messages, enums := s.enums, services := s.services, extensions := s.extensions }
        e.file false = .ok (.Ok files) := run
    simp only [continuation,bind_ok,core.result.Result.Insts.CoreOpsTry.branch,alloc.vec.Vec.deref_eq,
      meq,ShapeBound.index_eq _ _ placed,ieq]
    cases metamodel <;> cases imported <;>
      simp only [named,desc,Bool.eq_false_iff.mpr delim,resolved,Bool.false_eq_true,and_false,false_and,
        true_and,pick_true True.intro,pick_false id] <;>
      first | exact ret .on | exact ret (.err rfl)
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
    s.files s.messages s.enums s.services s.extensions number target optional symbol message x.1 x.2)
    (fun xs _ => ∀ e ∈ xs, e.file.val < s.files.val.length)
    (fun seen _ => ?_) (fun e xs seen all => ⟨role_entry linked (all e List.mem_cons_self),
      fun _ _ x hx => all x (List.mem_cons_of_mem _ hx)⟩)
    s.extensions.val false linked.placed.extensions
  cases seen <;> cases optional <;> simp only [Bool.false_eq_true,true_or,false_or,pick_true True.intro,pick_false id] <;>
    exact ret (.done rfl)

#print axioms role_gives
end AuthzProof.SchemaRules
