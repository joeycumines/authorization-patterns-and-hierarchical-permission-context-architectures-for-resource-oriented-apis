module
public import AuthzProof.WriteFieldReads

/-! §4.5. A service can have recursive message types. The writable shape
    queues their names, not individual paths. Each new name occupies one
    slot and each visit emits one complete row of fields. -/
@[expose] public section
open Aeneas.Bounded authz
namespace AuthzProof.SchemaRules
open Gives DescriptorSize

abbrev WriteRow := Vec descriptor.WriteField
abbrev ShapeState := Vec WriteRow × Vec Str

def AddColumn (s : Schema) (r : Resource) (m : Message) (st : Vec Str × WriteRow) (c : Column) :=
  Then (WriteMember s r m st.1 c) fun (v,field) =>
    Adds st.2 field fun row => Ok (v,row)

def ShapeRow (s : Schema) (r : Resource) (m : Message) (v : Vec Str) :=
  Goes (AddColumn s r m) Ok (v,alloc.vec.Vec.new _) m.fields.val

def ShapeNames (s : Schema) (r : Resource) := r.message :: s.messages.val.map (·.name)

theorem names_cover (s : Schema) (r : Resource) : ∀ m ∈ s.messages.val, m.name ∈ ShapeNames s r :=
  fun m h => List.mem_cons_of_mem _ (List.mem_map.mpr ⟨m,h,rfl⟩)

theorem names_room {s : Schema} (linked : Ready s) (r : Resource) :
    (ShapeNames s r).length + 1 < UScalarTy.Usize.size := by
  have limit := linked.wide.messages
  have cap : 1099511627776 + 2 < UScalarTy.Usize.size := by decide
  simp [ShapeNames];omega

theorem add_column_bound {s r m st c next} (inv : QueueBound (ShapeNames s r) st.1)
    (h : AddColumn s r m st c (.Ok next)) :
    QueueBound (ShapeNames s r) next.1 ∧ next.2.val.length = st.2.val.length + 1 := by
  obtain ⟨⟨_,_⟩,write,_,eq,same⟩ := Then.ok h
  cases same
  exact ⟨member_bound write (names_cover s r) inv,by simp [eq]⟩

structure ShapeInput (s : Schema) (r : Resource) : Prop where
  linked : Ready s
  fits : FitsPackage s
  plural : Short r.plural
  options : ∀ m ∈ s.messages.val, ∀ c ∈ m.fields.val, Fit c.options

theorem row_gives {s r} (valid : ShapeInput s r) (m : Message) (mem : m ∈ s.messages.val)
    (v : Vec Str) (inv : QueueBound (ShapeNames s r) v) :
    Gives Paired (descriptor.field_guards.members s r m v) (ShapeRow s r m v) := by
  let body := fun x : core.slice.iter.Iter Column × Vec Str × WriteRow =>
    descriptor.field_guards.members_loop.body s r m.file m.name m.fields m.map_entry m.options x.1 x.2.1 x.2.2
  refine each (body := body) (V := Paired) (step := AddColumn s r m) (stop := Ok)
    (fun xs st => QueueBound (ShapeNames s r) st.1 ∧
      st.2.val.length + xs.length ≤ m.fields.val.length ∧ xs ⊆ m.fields.val)
    (fun _ _ => ret (.done .ok)) (fun c xs st h => ⟨?_,?_⟩) m.fields.val
    (v,alloc.vec.Vec.new _) ⟨inv,by simp,fun _ h => h⟩
  · have fit := valid.options m mem c (h.2.2 List.mem_cons_self)
    obtain ⟨_,answer,run,view,unique⟩ := write_member_gives valid.linked valid.fits r valid.plural
      m mem c fit st.1 (h.1.room (names_room valid.linked r))
    have meaning : WriteMember s r m st.1 c = (· = answer) := funext fun o => propext (unique o)
    conv => arg 3; unfold AddColumn; rw [meaning]
    unfold body descriptor.field_guards.members_loop.body
    cases view with
    | err =>
      rw [then_err]
      refine known rfl (known run (ret (.err .err)))
    | @ok field w =>
      rw [then_ok]
      have small := h.2.1
      rw [List.length_cons] at small
      have cap : st.2.val.length + 1 < UScalarTy.Usize.size :=
        Nat.lt_of_le_of_lt (by omega) m.fields.bound
      refine known rfl (known run ?_)
      exact push_gives cap fun _ _ => ret .on
  · intro next step
    obtain ⟨ok,eq⟩ := add_column_bound h.1 step
    have small := h.2.1
    rw [List.length_cons] at small
    exact ⟨ok,by omega,fun _ mem => h.2.2 (List.mem_cons_of_mem _ mem)⟩

def Node (s : Schema) (r : Resource) (v : ShapeState) (id : Str) (o : Ans ShapeState) : Prop :=
  ∃ found, Scan.Lookup (fun m => m.name = id) s.messages.val found ∧
    (match found with
      | none => Refuse .UnresolvedType
      | some m => Then (ShapeRow s r m v.2) fun (w,row) =>
          Adds v.1 row fun rows => Ok (rows,w)) o

theorem node_growth {s r v id t} (inv : QueueBound (ShapeNames s r) v.2)
    (h : Node s r v id (.Ok t)) :
    QueueBound (ShapeNames s r) t.2 ∧ t.1.val.length = v.1.val.length+1 := by
  obtain ⟨_ | m,_,step⟩ := h
  · cases step
  obtain ⟨⟨_,_⟩,row,_,eq,same⟩ := Then.ok step
  cases same
  exact ⟨Goes.keeps (fun _ st => QueueBound (ShapeNames s r) st.1)
    (fun _ _ _ _ h one => (add_column_bound h one).1) inv row,by simp [eq]⟩

inductive ShapeWalk (s : Schema) (r : Resource) : ShapeState → Nat → Ans descriptor.Shape → Prop
  | done {v : ShapeState} {i} : v.2.val.length ≤ i → ShapeWalk s r v i (.Ok ⟨v.1⟩)
  | err {v : ShapeState} {i x e} : v.2.val[i]? = some x → Node s r v x (.Err e) →
      ShapeWalk s r v i (.Err e)
  | next {v : ShapeState} {i x w answer} : v.2.val[i]? = some x → Node s r v x (.Ok w) →
      ShapeWalk s r w (i+1) answer → ShapeWalk s r v i answer

private abbrev pack (v : ShapeState) (i : Std.Usize) := (v.1,v.2,i)
private abbrev shapeBody (s : Schema) (r : Resource) (t : Vec WriteRow × Vec Str × Std.Usize) :=
  descriptor.field_guards.shape_loop.body s r.message r.service r.noun r.name_field r.resource_type
    r.plural r.patterns t.1 t.2.1 t.2.2

private theorem node_gives {s r} (valid : ShapeInput s r) {v : ShapeState}
    (inv : QueueBound (ShapeNames s r) v.2) (i j : Std.Usize) (next : j.val = i.val+1)
    (len : v.1.val.length = i.val) (lt : i.val < v.2.val.length) :
    Gives (Advanced pack Eq j) (shapeBody s r (pack v i)) (Node s r v v.2.val[i.val]) := by
  have more : i < alloc.vec.Vec.len v.2 := ShapeBound.below.mpr lt
  have := valid.linked.indexed
  obtain ⟨found,lookup,spec⟩ := Lookup.message s v.2.val[i.val]
  have only (o) : Scan.Lookup (fun m => m.name = v.2.val[i.val]) s.messages.val o ↔ o = found :=
    ⟨fun h => h.unique spec,fun eq => eq.symm ▸ spec⟩
  conv => arg 3; ext; simp only [Node,only,exists_eq_left]
  simp only [shapeBody,descriptor.field_guards.shape_loop.body,more,ite_true,
    index_known (List.getElem?_eq_getElem lt),bind_ok,alloc.string.String.deref,alloc.string.String.as_str,lookup]
  cases found with
  | none => exact ret (.err rfl)
  | some m =>
    rw [Scan.Lookup] at spec
    obtain ⟨_,answer,call,view,unique⟩ := row_gives valid m spec.mem v.2 inv
    have meaning : ShapeRow s r m v.2 = (· = answer) := funext fun o => propext (unique o)
    cases view with
    | err =>
      conv => arg 3; simp only [meaning,then_err]
      exact known call (ret (.err rfl))
    | @ok row w =>
      conv => arg 3; simp only [meaning,then_ok]
      have cap : v.1.val.length + 1 < UScalarTy.Usize.size := by rw [len,← next]; exact j.bound
      refine known call ?_
      exact push_gives cap fun rows _ => known (advance_known i j next)
        (ret (Advanced.on (pack := pack) (s := (rows,w)) (V := Eq) (j := j)))

private theorem walk_gives {s r} (valid : ShapeInput s r) (fuel : Nat) (v : ShapeState) (i : Std.Usize)
    (inv : QueueBound (ShapeNames s r) v.2) (len : v.1.val.length = i.val)
    (budget : i.val+fuel = UScalarTy.Usize.size) :
    Gives Eq (iterate (shapeBody s r) fuel (pack v i)) (ShapeWalk s r v i.val) := by
  induction fuel generalizing i v with
  | zero => have := i.bound;omega
  | succ n ih =>
    by_cases lt : i.val < v.2.val.length
    · let j : Std.Usize := ⟨i.val+1,Nat.lt_of_le_of_lt lt v.2.bound⟩
      have here := List.getElem?_eq_getElem lt
      obtain ⟨_,_,call,view,unique⟩ := node_gives valid inv i j rfl len lt
      cases view with
      | @on w =>
        have step := (unique _).mpr rfl
        obtain ⟨kept,rows⟩ := node_growth inv step
        rw [iterate,call]
        refine (ih w j kept (by rw [rows,len]) (by dsimp [j];omega)).same
          fun o => ⟨?_,fun h => .next here step h⟩
        intro h
        cases h with
        | done => omega
        | err index bad => rw [here] at index; cases index; cases (unique _).mp bad
        | next index next tail => rw [here] at index;cases index;cases (unique _).mp next;exact tail
      | @err c e eq =>
        cases eq
        rw [iterate,call]
        refine ⟨_,_,rfl,rfl,fun o => ⟨?_,fun h => h ▸ .err here ((unique _).mpr rfl)⟩⟩
        intro h
        cases h with
        | done => omega
        | err index bad => rw [here] at index;cases index;cases (unique _).mp bad;rfl
        | next index next _ => rw [here] at index;cases index;cases (unique _).mp next
    · have stop : ¬ i < alloc.vec.Vec.len v.2 := mt ShapeBound.below.mp lt
      have last : shapeBody s r (pack v i) = .ok (.done (.Ok ⟨v.1⟩)) := by
        simp [shapeBody,descriptor.field_guards.shape_loop.body,stop]
      rw [iterate_done last]
      refine ⟨_,_,rfl,rfl,fun o => ⟨?_,fun h => h ▸ .done (Nat.le_of_not_lt lt)⟩⟩
      intro h
      cases h with
      | done => rfl
      | err here _ | next here _ _ => rw [List.getElem?_eq_none (Nat.le_of_not_lt lt)] at here;cases here

def Seeds (r : Resource) : Vec Str :=
  if r.message.bytes.val = [] then alloc.vec.Vec.new _
  else ⟨[r.message],by change 1 < UScalarTy.Usize.size;decide⟩

def WriterShape (s : Schema) (r : Resource) :=
  ShapeWalk s r (alloc.vec.Vec.new _,Seeds r) 0

theorem shape_gives {s r} (valid : ShapeInput s r) :
    Gives Eq (descriptor.field_guards.shape s r) (WriterShape s r) := by
  have start : QueueBound (ShapeNames s r) (Seeds r) := by
    unfold Seeds;split <;> simp [QueueBound,ShapeNames]
  have scan := walk_gives valid UScalarTy.Usize.size (alloc.vec.Vec.new _,Seeds r)
    ⟨0,by decide⟩ start rfl (Nat.zero_add _)
  have call : Gives Eq (descriptor.field_guards.shape_loop s r.message r.service r.noun
      r.name_field r.resource_type r.plural r.patterns (alloc.vec.Vec.new _) (Seeds r) ⟨0,by decide⟩)
      (WriterShape s r) := scan
  unfold descriptor.field_guards.shape WriterShape
  refine known (textIsEmpty _) ?_
  open_join startShape
  refine becomes (y := startShape (Seeds r)) ?_ call
  clear_value startShape
  by_cases h : r.message.bytes.val = []
  · simp only [Seeds,h,decide_true,ite_true,bind_ok]
  · simp only [Seeds,h,decide_false,Bool.false_eq_true,ite_false]
    rfl

#print axioms row_gives
#print axioms shape_gives
end AuthzProof.SchemaRules
