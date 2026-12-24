module
public import AuthzProof.PathReads

/-! §4.2. Field-path lookup follows message edges and counts exactly the
    repeated components. The resolved file is that of the last field,
    not necessarily the file containing the RPC. -/
@[expose] public section
open Aeneas.Bounded authz
namespace AuthzProof.SchemaRules
open Gives

abbrev ResolvedField := descriptor.register.ResolvedField

theorem copy_column (c : Column) :
    descriptor.schema.Column.Insts.CoreCloneClone.clone c = .ok c := by
  obtain ⟨_,_,_,_,ty,_,group,_,_,_,opts⟩ := c
  cases ty <;> cases group <;>
    simp only [descriptor.schema.Column.Insts.CoreCloneClone.clone,textClone,lift,bind_ok,
      CatalogReady.record_same,core.option.Option.clone] <;> rfl

def AtField (m : Message) (c : Column) (count : Nat) (o : Ans (ResolvedField × Std.Usize)) :=
  ∃ n : Std.Usize, n.val = count ∧ o = .Ok (⟨c,m.name,m.file⟩,n)

def ThroughField (s : Schema) (c : Column) (next : Message → Ans (ResolvedField × Std.Usize) → Prop) :=
  Pick (c.kind = ⟨11,by decide⟩)
    (match c.type_name with
      | none => Refuse .InvalidMethodShape
      | some ty => WithMessage s ty next)
    (Refuse .InvalidMethodShape)

def Follow (s : Schema) : List PathPart → Str → Nat → Ans (ResolvedField × Std.Usize) → Prop
  | [],_,_ => Refuse .InvalidMethodShape
  | p :: ps,id,count =>
    WithMessage s id fun m =>
    ColumnNamed m p.name fun
      | none => Refuse .InvalidMethodShape
      | some c =>
        let n := count + (if p.repeated then 1 else 0)
        Pick (c.repeated = p.repeated)
          (if ps.isEmpty then AtField m c n
           else ThroughField s c (fun child => Follow s ps child.name n))
          (Refuse .InvalidMethodShape)

def ResolvePath (s : Schema) (input : Message) (path : Str) (o : Ans (ResolvedField × Std.Usize)) : Prop :=
  ∃ parts, FieldPath path parts ∧
    (match parts with
    | none => Refuse .InvalidMethodShape
    | some ps => Follow s ps.val input.name 0) o

theorem message_choice (s : Schema) [NameTables.Indexed s] (id : Str) :
    ∃ m, descriptor.schema.Schema.message s id = .ok m ∧
      ∀ other, Scan.Lookup (fun m => m.name = id) s.messages.val other ↔ other = m := by
  obtain ⟨m,run,lookup⟩ := Lookup.message s id
  exact ⟨m,run,fun _ => ⟨fun h => h.unique lookup,fun e => e.symm ▸ lookup⟩⟩

theorem field_choice (m : Message) (name : Str) :
    ∃ c, descriptor.schema.Message.named m name.bytes = .ok c ∧
      ∀ other, Scan.Lookup (fun c => c.name.bytes.val = name.bytes.val) m.fields.val other ↔ other = c := by
  obtain ⟨c,run,lookup⟩ := Lookup.named m name.bytes
  exact ⟨c,run,fun _ => ⟨fun h => h.unique lookup,fun e => e.symm ▸ lookup⟩⟩

private abbrev followBody (s : Schema) (parts : Segments) (v : Str × Std.Usize × Std.Usize) :=
  descriptor.register.Schema.resolve_field_path_loop.body s parts v.1 v.2.1 v.2.2

private theorem at_field (m : Message) (c : Column) (n : Std.Usize) :
    Gives Eq (Result.ok (core.result.Result.Ok (⟨c,m.name,m.file⟩,n))) (AtField m c n.val) := by
  refine ⟨_,_,rfl,rfl,fun o => ⟨?_,fun e => ⟨n,rfl,e⟩⟩⟩
  rintro ⟨j,eq,h⟩;rw [UScalar.val_inj eq] at h;exact h

set_option maxHeartbeats 1400000 in
private theorem follow_gives (s : Schema) [NameTables.Indexed s] (parts : Segments) (xs : List PathPart)
    (id : Str) (count i : Std.Usize) (fuel : Nat)
    (len : i.val + xs.length = parts.val.length)
    (drop : parts.val.drop i.val = xs) (small : count.val ≤ i.val) (budget : xs.length < fuel) :
    Gives Eq (iterate (followBody s parts) fuel (id,count,i)) (Follow s xs id count.val) := by
  induction xs generalizing id count i fuel with
  | nil =>
    have stop : ¬ i < alloc.vec.Vec.len parts := mt ShapeBound.below.mp (by simp at len;omega)
    cases fuel with
    | zero => omega
    | succ n =>
      rw [iterate];simp only [followBody,descriptor.register.Schema.resolve_field_path_loop.body,
        ite_eq_right stop]
      exact ret rfl
  | cons p xs ih =>
    rw [List.length_cons] at len budget
    have lt : i.val < parts.val.length := by omega
    have more := ShapeBound.below.mpr lt
    rw [List.drop_eq_getElem_cons lt,List.cons.injEq] at drop
    have here : parts.val[i.val]? = some p := by rw [List.getElem?_eq_getElem lt,drop.1]
    let j : Std.Usize := ⟨i.val+1,Nat.lt_of_le_of_lt lt parts.bound⟩
    let inc : Std.Usize := ⟨count.val+1,by have := parts.bound;omega⟩
    cases fuel with
    | zero => omega
    | succ n =>
      obtain ⟨m,run,spec⟩ := message_choice s id
      conv => arg 3; ext; simp only [Follow,WithMessage,spec,exists_eq_left]
      rw [iterate]
      simp only [followBody,descriptor.register.Schema.resolve_field_path_loop.body,
        more,ite_true,index_known here,alloc.string.String.deref,alloc.string.String.as_str,run,bind_ok]
      cases m with
      | none => exact ret rfl
      | some m =>
        obtain ⟨c,read,found⟩ := field_choice m p.name
        conv => arg 3;ext;simp only [ColumnNamed,found,exists_eq_left]
        simp only [alloc.string.String.as_bytes,read,bind_ok]
        cases c with
        | none => exact ret rfl
        | some c =>
          conv => arg 3;dsimp only
          by_cases repeatEq : c.repeated = p.repeated
          case neg =>
            rw [pick_false repeatEq]
            cases h : p.repeated <;> cases hc : c.repeated <;> simp [h,hc] at repeatEq ⊢ <;> exact ret rfl
          rw [pick_true repeatEq]
          cases xs with
          | nil =>
            have last : j = alloc.vec.Vec.len parts := UScalar.val_inj
              (by change i.val + 1 = (Slice.len parts).val;rw [Slice.len_val];simp at len;exact len)
            cases rep : p.repeated <;>
              simp only [repeatEq,rep,Bool.false_eq_true,ite_false,ite_true,advance_known count inc rfl,
                advance_known i j rfl,bind_ok,ite_eq_left last,copy_column,textClone,List.isEmpty_nil]
            · exact at_field m c count
            · exact at_field m c inc
          | cons x rest =>
            have notLast : j ≠ alloc.vec.Vec.len parts := by
              intro e
              have stop : i.val+1 = parts.val.length := (congrArg UScalar.val e).trans parts.len_val
              rw [List.length_cons] at len;omega
            simp only [ThroughField,List.isEmpty_cons,Bool.false_eq_true,ite_false]
            by_cases msg : c.kind = ⟨11,by decide⟩
            case neg =>
              rw [pick_false msg]
              cases rep : p.repeated <;>
                simp [repeatEq,rep,advance_known count inc rfl,advance_known i j rfl,notLast,msg] <;>
                exact ret rfl
            rw [pick_true msg]
            cases tyEq : c.type_name with
            | none =>
              cases rep : p.repeated <;>
                simp [repeatEq,rep,advance_known count inc rfl,advance_known i j rfl,notLast,msg] <;>
                exact ret rfl
            | some ty =>
              obtain ⟨child,resolve,only⟩ := message_choice s ty
              conv => arg 3;ext;simp only [WithMessage,only,exists_eq_left]
              cases child with
              | none =>
                cases rep : p.repeated <;>
                  simp [repeatEq,rep,advance_known count inc rfl,advance_known i j rfl,notLast,msg,resolve] <;>
                  exact ret rfl
              | some child =>
                have next (k : Std.Usize) (ok : k.val ≤ j.val) :=
                  ih child.name k j n (by dsimp [j];rw [List.length_cons] at len;omega) drop.2 ok (by omega)
                cases rep : p.repeated <;>
                  simp [repeatEq,rep,advance_known count inc rfl,advance_known i j rfl,notLast,msg,resolve,textClone]
                · exact next count (by dsimp [j];omega)
                · exact next inc (by dsimp [j,inc];omega)

theorem resolve_path_gives (s : Schema) [NameTables.Indexed s] (input : Message) (path : Str) :
    Gives Eq (descriptor.register.Schema.resolve_field_path s input path) (ResolvePath s input path) := by
  unfold descriptor.register.Schema.resolve_field_path ResolvePath
  refine bind_fact (path_gives path) (fun ps _ => ?_)
  cases ps with
  | none => exact ret rfl
  | some parts =>
    exact known (textClone _) (follow_gives s parts parts.val input.name ⟨0,by decide⟩ ⟨0,by decide⟩ _
      (Nat.zero_add _) rfl (Nat.le_refl _) parts.bound)

theorem resolved_origin {s input path field count}
    (h : ResolvePath s input path (.Ok (field,count))) :
    ∃ m ∈ s.messages.val, field.field ∈ m.fields.val ∧ field.file = m.file ∧ field.message = m.name := by
  obtain ⟨_ | ps,_,h⟩ := h
  · cases h
  suffices aux : ∀ xs id n, Follow s xs id n (.Ok (field,count)) →
      ∃ m ∈ s.messages.val, field.field ∈ m.fields.val ∧ field.file = m.file ∧ field.message = m.name from
    aux _ _ _ h
  intro xs
  induction xs with
  | nil => intro _ _ bad;cases bad
  | cons p xs ih =>
    intro id n step
    rw [Follow] at step
    obtain ⟨_ | m,hm,step⟩ := step
    · cases step
    obtain ⟨_ | c,hc,step⟩ := step
    · cases step
    rcases step with ⟨_,step⟩ | ⟨_,bad⟩
    · split at step
      · obtain ⟨_,_,eq⟩ := step
        cases eq
        simp only [Scan.Lookup] at hm hc
        exact ⟨m,hm.mem,hc.mem,rfl,rfl⟩
      rcases step with ⟨_,step⟩ | ⟨_,bad⟩
      · cases ty : c.type_name <;> rw [ty] at step
        · cases step
        obtain ⟨_ | _,_,next⟩ := step
        · cases next
        exact ih _ _ next
      cases bad
    cases bad

#print axioms resolve_path_gives
#print axioms resolved_origin
end AuthzProof.SchemaRules
