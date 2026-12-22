module
public import AuthzProof.Diagnostic
public import AuthzProof.Status
public import AuthzProof.NameBytes
public import AuthzProof.Storage

/-! §4.3. Denials echo only a public spelling and the permission to
    report. A resolved alias must not reveal a private parent. The
    application of operator alerts is separate from this wire payload. -/
@[expose] public section
open Aeneas.Bounded authz
namespace AuthzProof.Denial
open Gives

def Message (key resource : Str) :=
  (pb%"Permission '").bytes.val ++ key.bytes.val ++
    if resource.bytes.val = [] then (pb%"' denied (or the resource might not exist).").bytes.val
    else (pb%"' denied on resource '").bytes.val ++ resource.bytes.val ++
      (pb%"' (or it might not exist).").bytes.val

def Formatted (domain key resource : Str) (s : server.Status) :=
  ∃ text, text.bytes.val = Message key resource ∧
    s = ⟨.Single (.Denied text key resource),domain,alloc.vec.Vec.new _⟩

def Issued (domain key supplied : Str) (s : server.Status) :=
  ∃ resource, Diagnostic.Render 0 supplied.bytes.val resource.bytes.val ∧ Formatted domain key resource s

private theorem format (domain key resource : Str)
    (room : 60 + key.bytes.val.length + resource.bytes.val.length < UScalarTy.Usize.size) :
    Gives Eq (server.Status.denied_diagnostic domain key resource) (Formatted domain key resource) := by
  have introLen : (pb%"Permission '").bytes.val.length = 12 := rfl
  obtain ⟨stem,beginning,eq⟩ := Text.append pb%"Permission '" key (by omega)
  suffices h : ∃ text, server.Status.denied_diagnostic domain key resource =
      .ok ⟨.Single (.Denied text key resource),domain,alloc.vec.Vec.new _⟩ ∧
      text.bytes.val = Message key resource by
    obtain ⟨text,run,word⟩ := h
    refine ⟨_,_,run,rfl,fun s => ⟨?_,fun same => ⟨text,word,same⟩⟩⟩
    rintro ⟨other,h,rfl⟩
    rw [show other = text from NameParse.str_ext (h.trans word.symm)]
  have len : stem.bytes.val.length = 12 + key.bytes.val.length := by
    rw [eq,List.length_append,introLen]
  unfold server.Status.denied_diagnostic
  have test : core.str.Str.is_empty resource = .ok (decide (resource.bytes.val = [])) := textIsEmpty _
  simp only [alloc.string.String.from_str,bind_ok,beginning,test]
  by_cases empty : resource.bytes.val = []
  · have last : (pb%"' denied (or the resource might not exist).").bytes.val.length = 43 := rfl
    obtain ⟨msg,run,bytes⟩ := Text.append stem pb%"' denied (or the resource might not exist)." (by omega)
    exact ⟨msg,by simp only [empty,decide_true,ite_true,run,bind_ok];rfl,
      by rw [bytes,eq,Message,ite_eq_left empty]⟩
  have separator : (pb%"' denied on resource '").bytes.val.length = 22 := rfl
  have last : (pb%"' (or it might not exist).").bytes.val.length = 26 := rfl
  obtain ⟨head,h1,b1⟩ := Text.append stem pb%"' denied on resource '" (by omega)
  obtain ⟨mid,h2,b2⟩ := Text.append head resource (by rw [b1,List.length_append];omega)
  obtain ⟨msg,h3,b3⟩ := Text.append mid pb%"' (or it might not exist)."
    (by rw [b2,b1,List.length_append,List.length_append];omega)
  refine ⟨msg,?_,?_⟩
  · simp only [empty,decide_false,Bool.false_eq_true,ite_false,h1,h2,h3,bind_ok];rfl
  · simp only [Message,ite_eq_right empty,b3,b2,b1,eq,List.append_assoc]

theorem denied (domain key supplied : Str) (valid : Utf8Valid supplied.bytes.val)
    (keySize : key.bytes.val.length ≤ Storage.userEnd)
    (live : supplied.bytes.val.length ≤ Storage.userEnd) :
    Gives Eq (server.Status.denied domain key supplied) (Issued domain key supplied) := by
  have cap : 60 + Storage.userEnd + 2 * Storage.userEnd < UScalarTy.Usize.size := by decide
  obtain ⟨resource,_,run,rfl,only⟩ := Diagnostic.diagnostic supplied valid (by omega)
  have size := Diagnostic.Render.bound ((only resource).mpr rfl)
  unfold server.Status.denied
  refine known run (known rfl ?_)
  exact (format domain key resource (by omega)).same (by intro; simp only [Issued,only,exists_eq_left])

def BatchName (plan : request.Plan) : Str :=
  match plan.parent with
  | none => pb%""
  | some check => check.supplied

theorem batch (domain key : Str) (plan : request.Plan)
    (valid : Utf8Valid (BatchName plan).bytes.val) (keySize : key.bytes.val.length ≤ Storage.userEnd)
    (live : (BatchName plan).bytes.val.length ≤ Storage.userEnd) :
    Gives Eq (server.batch_denial domain plan key) (Issued domain key (BatchName plan)) := by
  have give := denied domain key _ valid keySize live
  unfold server.batch_denial
  cases h : plan.parent <;> rw [BatchName,h] at give ⊢ <;> exact give

def PublicName (check : request.Check) (word : Str) : Prop :=
  match check.indirect, check.target with
  | false, .ParentOf _ =>
    (∃ n p, Spells check.supplied.bytes.val n ∧ Canonical p ∧
      p.segments.val = Hierarchy.above n.segments.val ∧ word = p.path) ∨
    ((∃ e, NameParse.Refusal check.supplied.bytes.val e) ∧ word = check.supplied)
  | _,_ => word = check.supplied

theorem public_name (domain : Str) (check : request.Check) (valid : Utf8Valid check.supplied.bytes.val) :
    ∃ word, server.check_denial domain check = server.Status.denied domain check.reported word ∧
      (∀ x, PublicName check x ↔ x = word) ∧ Utf8Valid word.bytes.val ∧
      word.bytes.val.length ≤ max check.supplied.bytes.val.length 65536 := by
  unfold server.check_denial PublicName
  cases check.indirect <;> cases check.target <;> try solve |
    exact ⟨check.supplied,rfl,fun _ => Iff.rfl,valid,Nat.le_max_left _ _⟩
  obtain ⟨answer,run,spec⟩ := NameParse.parse_total check.supplied valid
  have unique (res) : NameParse.Meaning check.supplied.bytes.val res ↔ res = answer :=
    ⟨fun h => NameParse.Meaning.unique h spec,fun h => h.symm ▸ spec⟩
  have success (n) : Spells check.supplied.bytes.val n ↔ core.result.Result.Ok n = answer := unique (.Ok n)
  have failure (e) : NameParse.Refusal check.supplied.bytes.val e ↔ core.result.Result.Err e = answer := unique (.Err e)
  cases answer with
  | Err e =>
    refine ⟨check.supplied,?_,?_,valid,Nat.le_max_left _ _⟩
    · simp [alloc.string.String.deref,alloc.string.String.as_str,run]
    · simp [success,failure]
  | Ok n =>
    obtain ⟨parent,call,canonical,parts⟩ := NameBytes.parent_closed (path := n) (.inr ⟨_,spec⟩)
    obtain ⟨limit,text,_⟩ := NameBytes.limits canonical
    refine ⟨parent.path,?_,?_,text,Nat.le_trans limit (Nat.le_max_right _ _)⟩
    · simp [alloc.string.String.deref,alloc.string.String.as_str,run,call,name.Name.into_string]
    intro x
    simp only [success,failure,core.result.Result.Ok.injEq,false_and,
      reduceCtorEq,exists_false,or_false]
    refine ⟨?_,fun h => ⟨n,parent,rfl,canonical,parts,h⟩⟩
    rintro ⟨_,p,rfl,good,above,rfl⟩
    rw [(NameBytes.components_equal good canonical).mp (above.trans parts.symm)]

def ForCheck (domain : Str) (check : request.Check) (s : server.Status) :=
  ∃ word, PublicName check word ∧ Issued domain check.reported word s

theorem for_check (domain : Str) (check : request.Check)
    (valid : Utf8Valid check.supplied.bytes.val)
    (keySize : check.reported.bytes.val.length ≤ Storage.userEnd)
    (live : check.supplied.bytes.val.length ≤ Storage.userEnd) :
    Gives Eq (server.check_denial domain check) (ForCheck domain check) := by
  obtain ⟨word,call,only,text,len⟩ := public_name domain check valid
  rw [call]
  exact (denied domain _ word text keySize (Nat.le_trans len (Nat.max_le.mpr ⟨live,by decide⟩))).same
    (by intro; simp only [ForCheck,only,exists_eq_left])

#print axioms denied
#print axioms batch
#print axioms for_check
end AuthzProof.Denial
