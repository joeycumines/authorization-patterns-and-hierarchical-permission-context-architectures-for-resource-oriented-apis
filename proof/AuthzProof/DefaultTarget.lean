module
public import AuthzProof.RequirementBinding

/-! §4.2. In the absence of a target annotation, `name` takes precedence
    over `parent`, then the first singular resource body supplies its own
    name. A present but malformed higher-priority field stops the search. -/
@[expose] public section
open Aeneas.Bounded authz
namespace AuthzProof.SchemaRules
open Gives DescriptorSize

def ResolveType (rs : Vec Resource) (stated : Str) (ref : Option Str) (k : Str → Ans α → Prop) :=
  let checked := Then (RequiredType rs stated) k
  Pick (stated.bytes.val = [])
    (match ref with
    | none => Refuse .InvalidReference
    | some name => k name)
    (match ref with
    | none => checked
    | some name => Pick (name ≠ stated) (Refuse .InvalidReference) checked)

def DefaultReference (s : Schema) (m : Message) (stated : Str) (rs : Vec Resource) (path : Str)
    (parent : Bool) :=
  Then (StringFieldMeaning m path) fun c =>
  Then (ReferenceText s m.file c parent) fun ref =>
  ResolveType rs stated ref fun id => Ok (id,path)

def InBody (s : Schema) (input : Message) (rs : Vec Resource) (c : Column) (r : Resource) :=
  Then (RequiredType rs r.resource_type) fun id =>
  Named c.name r.name_field fun path =>
  Then (ResolvePath s input path) fun (field,n) =>
  Pick (n.val > 0) (Refuse .InvalidMethodShape) <|
  Pick (field.field.kind ≠ ⟨9,by decide⟩) (Refuse .InvalidMethodShape) <|
  Pick (field.field.repeated = true) (Refuse .InvalidMethodShape) (Ok (id,path))

def BodyDefault (s : Schema) (input : Message) (stated : Str) (rs : Vec Resource) :
    List Column → Ans (Str × Str) → Prop
  | [] => Pick (stated.bytes.val = []) (Refuse .InvalidMethodShape)
      (Then (RequiredType rs stated) fun id => Ok (id,pb%"name"))
  | c :: cs =>
    let rest := BodyDefault s input stated rs cs
    Pick (c.kind = ⟨11,by decide⟩ ∧ c.repeated = false)
      (match c.type_name with
      | none => rest
      | some message => fun o => ∃ r, ResourceMessage rs message r ∧
          (match r with | none => rest | some r => InBody s input rs c r) o)
      rest

def DefaultTarget (s : Schema) (m : Message) (stated : Str) (rs : Vec Resource) :=
  Pick (HasField m pb%"name") (DefaultReference s m stated rs pb%"name" false) <|
  Pick (HasField m pb%"parent") (DefaultReference s m stated rs pb%"parent" true)
    (BodyDefault s m stated rs m.fields.val)

theorem finishes {α β : Type} {body : α → Result (ControlFlow α β)} {x n Q}
    (done : Gives (Ended Eq) (body x) Q) : Gives Eq (iterate body (n+1) x) Q := by
  obtain ⟨_,_,run,⟨rfl⟩,spec⟩ := done
  exact ⟨_,_,iterate_done run,rfl,spec⟩

set_option maxHeartbeats 1200000 in
private theorem body_default_gives {s : Schema} [NameTables.Indexed s] (names : FieldsKnown s) {m} (mem : m ∈ s.messages.val)
    (stated : Str) {rs} (sizes : SizedList rs) :
    Gives Eq (descriptor.register.Schema.default_target_loop s m stated rs ⟨0,by decide⟩)
      (BodyDefault s m stated rs m.fields.val) := by
  let body := descriptor.register.Schema.default_target_loop.body s m stated rs
  suffices aux : ∀ (xs : List Column) (i : Std.Usize) (fuel : Nat),
      i.val + xs.length = m.fields.val.length → m.fields.val.drop i.val = xs → xs.length < fuel →
      Gives Eq (iterate body fuel i) (BodyDefault s m stated rs xs) from
    aux _ ⟨0,by decide⟩ _ (Nat.zero_add _) rfl m.fields.bound
  intro xs
  induction xs with
  | nil =>
    intro i fuel len _ budget
    have stop : ¬ i < alloc.vec.Vec.len m.fields := mt ShapeBound.below.mp (by simp at len;omega)
    cases fuel with
    | zero => omega
    | succ n =>
      apply finishes
      unfold body descriptor.register.Schema.default_target_loop.body
      rw [ite_eq_right stop,BodyDefault]
      exact known (textIsEmpty stated) (pick_known (fun _ => ret (.done rfl)) fun _ =>
        tries (required_type rs stated) (fun _ _ => ret (.done rfl)) (fun _ => ⟨_,rfl,.done rfl⟩))
  | cons c xs ih =>
    intro i fuel len drop budget
    rw [List.length_cons] at len budget
    have lt : i.val < m.fields.val.length := by omega
    have more : i < alloc.vec.Vec.len m.fields := ShapeBound.below.mpr lt
    rw [List.drop_eq_getElem_cons lt,List.cons.injEq] at drop
    have here : m.fields.val[i.val]? = some c := by rw [List.getElem?_eq_getElem lt,drop.1]
    let j : Std.Usize := ⟨i.val+1,Nat.lt_of_le_of_lt lt m.fields.bound⟩
    cases fuel with
    | zero => omega
    | succ n =>
      have tail := ih j n (by dsimp [j];omega) drop.2 (by omega)
      rw [BodyDefault]
      by_cases message : c.kind = ⟨11,by decide⟩ ∧ c.repeated = false
      case neg =>
        have go : body i = .ok (.cont j) := by
          by_cases kind : c.kind = ⟨11,by decide⟩
          · have rep : c.repeated = true := by
              cases e : c.repeated
              · exact (message ⟨kind,e⟩).elim
              rfl
            simp [body,descriptor.register.Schema.default_target_loop.body,more,index_known here,kind,rep,
              advance_known i j rfl]
          simp [body,descriptor.register.Schema.default_target_loop.body,more,index_known here,kind,
            advance_known i j rfl]
        rw [pick_false message,iterate_step go];exact tail
      rw [pick_true message]
      cases ty : c.type_name with
      | none =>
        have go : body i = .ok (.cont j) := by
          simp [body,descriptor.register.Schema.default_target_loop.body,more,index_known here,
            message.1,message.2,ty,advance_known i j rfl]
        rw [iterate_step go];exact tail
      | some id =>
        obtain ⟨r,_,run,rfl,only⟩ := resource_message rs id
        conv => arg 3;ext;simp only [only,exists_eq_left]
        cases r with
        | none =>
          have go : body i = .ok (.cont j) := by
            simp [body,descriptor.register.Schema.default_target_loop.body,more,index_known here,
              message.1,message.2,ty,run,advance_known i j rfl]
          rw [iterate_step go];exact tail
        | some r =>
          have found := (only _).mpr rfl
          simp only [ResourceMessage,Scan.Lookup] at found
          have first := names m mem c (List.mem_of_getElem? here)
          have second := (sizes r found.mem).2.2.2.1
          have max : limit + 1 + limit < UScalarTy.Usize.size := by decide
          apply finishes
          simp only [body,descriptor.register.Schema.default_target_loop.body,more,ite_true,index_known here,
            message.1,message.2,ty,run,bind_ok,Bool.false_eq_true,ite_false]
          refine tries (required_type rs _) (fun _ _ => known rfl (known rfl ?_))
            (fun _ => ⟨_,rfl,.done rfl⟩)
          refine named_gives (by unfold Short at *;omega) (fun path _ => ?_)
          refine tries (resolve_path_gives s m path) (fun pair _ => ?_) (fun _ => ⟨_,rfl,.done rfl⟩)
          obtain ⟨_,k⟩ := pair
          exact pick_iff (Iff.rfl : k > (⟨0,by decide⟩ : Std.Usize) ↔ k.val > 0)
            (fun _ => ret (.done rfl)) (fun _ =>
            pick_iff bne_iff_ne (fun _ => ret (.done rfl)) (fun _ =>
            pick (fun _ => ret (.done rfl)) (fun _ => ret (.done rfl))))

set_option hygiene false in
macro "implicit_reference" : tactic => `(tactic| (
  refine known rfl (tries (string_field_gives m _) (fun c _ => ?_) (by passes))
  refine tries (reference_text_gives linked (linked.message_file m mem) c _)
    (fun ref _ => ?_) (by passes)
  refine known (textIsEmpty stated) (pick_known (fun _ => ?_) (fun _ => ?_))
  · cases ref <;> exact ret rfl
  cases ref with
  | none => exact tries (required_type rs stated) (fun _ _ => ret rfl) (by passes)
  | some _ => exact known (ne_default _ _) (pick_known (fun _ => ret rfl) (fun _ =>
      tries (required_type rs stated) (fun _ _ => ret rfl) (by passes)))))

theorem default_gives {s : Schema} (linked : Ready s) (names : FieldsKnown s) {m}
    (mem : m ∈ s.messages.val) (stated : Str) {rs} (sizes : SizedList rs) :
    Gives Eq (descriptor.register.Schema.default_target s m stated rs) (DefaultTarget s m stated rs) := by
  unfold descriptor.register.Schema.default_target DefaultTarget
  obtain ⟨_,name,test⟩ := has_field m pb%"name"
  obtain ⟨_,parent,above⟩ := has_field m pb%"parent"
  refine known rfl (known name (pick_iff test (fun _ => ?_) (fun _ => ?_)))
  · implicit_reference
  refine known rfl (known parent (pick_iff above (fun _ => ?_)
    (fun _ => body_default_gives names mem stated sizes)))
  implicit_reference

#print axioms default_gives
end AuthzProof.SchemaRules
