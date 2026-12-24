module
public import AuthzProof.FieldReads

/-! Reading messages gives exactly the messages declared, at every depth. -/

@[expose] public section
open Aeneas.Bounded authz
open AuthzProof.SchemaDecodeExact (Qualified InheritMeaning)
open AuthzProof.SchemaDecodeFieldsExact (integerVal numberVal SyntheticMeaning MemberCount keyOf)
open AuthzProof.SchemaTotalBound (allCost allCostAt levelBudget declBudget)

namespace AuthzProof.SchemaRules
open Gives DescriptorSize
variable {γ : Type}

/-! ## A message's fields -/

/-- What `oneofs` returns: the groups, and the table that lists them. -/
def Listed (c : core.result.Result (Vec Str) descriptor.RegistrationError × descriptor.schema.table.Table) (o : Ans (Vec Str)) : Prop :=
  c.1 = o ∧ ∀ v, o = .Ok v → Tabled c.2 v.val

theorem groups_gives {r : Record} (fit : Fit r) {t} (ht : Tabled t []) : Gives Listed (descriptor.schema.fields.oneofs r t) (Groups r) := by
  refine tries (kids_gives r _) (fun ds hds => ?_) (fun e => ⟨_, rfl, rfl, fun _ h => by cases h⟩)
  refine each_as (body := fun x => descriptor.schema.fields.oneofs_loop.body x.1 x.2.1 x.2.2)
    (fun xs c v => c.2 = v ∧ Tabled c.1 v.val ∧ 2 * (v.val.length + xs.length) < UScalarTy.Usize.size ∧ ∀ d ∈ xs, Fit d)
    (fun c v inv => ?_) (fun d ds c v inv => ?_) ds.val (t, alloc.vec.Vec.new _) (alloc.vec.Vec.new _) ⟨rfl, ht, ?_, kids_fit fit hds⟩
  · obtain ⟨names, _⟩ := c; obtain ⟨rfl, lists, _⟩ := inv
    exact known rfl (ret (.done ⟨rfl, fun _ h => by cases h; exact lists⟩))
  · obtain ⟨names, _⟩ := c; obtain ⟨rfl, lists, room, fits⟩ := inv
    simp only [List.length_cons] at room
    refine known rfl (tries (local_gives d) (fun name hn => ?_) (fun e => ⟨_, rfl, .err ⟨rfl, fun _ h => by cases h⟩⟩))
    refine adding_gives lists (by dsimp only at room ⊢; omega) (local_short (fits d (by simp)) hn) (fun t => ⟨_, rfl, .err ⟨rfl, fun _ h => by cases h⟩⟩) fun t' lists' _ => ?_
    refine push_gives (by dsimp only at room ⊢; omega) fun w hw => ret (.on ?_)
    exact ⟨rfl, by rw [hw]; exact lists', by rw [hw]; simp at room ⊢; omega, fun d m => fits d (by simp [m])⟩
  · have := kids_count hds
    have : allCostAt (tag 8) r.fields.val ≤ 16777216 := Nat.le_trans (SchemaTotalBound.allCostAt_le_allCost ..) fit
    exact Nat.lt_of_le_of_lt (show _ ≤ 33554432 by simp; omega) (by decide)

theorem groups_count {r : Record} (fit : Fit r) {groups : Vec Str} (h : Groups r (.Ok groups)) : groups.val.length ≤ 16777216 := by
  obtain ⟨ds, hds, h⟩ := Then.ok h
  have := Goes.keeps (fun xs (v : Vec Str) => v.val.length + xs.length ≤ ds.val.length) (fun d xs v w inv h => by
    obtain ⟨_, _, h⟩ := Then.ok h
    rcases h with ⟨_, h⟩ | ⟨_, _, hw, e⟩
    · cases h
    · cases e; rw [hw]; simp at inv ⊢; omega) (by simp) h
  have := kids_count hds
  have : allCostAt (tag 8) r.fields.val ≤ 16777216 := Nat.le_trans (SchemaTotalBound.allCostAt_le_allCost ..) fit
  simp only [List.length_nil] at *; omega

/-- An optional field of its own group names one of the groups. -/
theorem synthetic_group {base groups p3 d f} (h : FieldDecl base groups p3 false d (.Ok f)) (made : Synthetic d) :
    (numberVal d (tag 9)).val < groups.length := by
  obtain ⟨_, _, h⟩ := Then.ok h
  rcases h with ⟨_, bad⟩ | ⟨_, h⟩
  · cases bad
  rcases h with ⟨_, bad⟩ | ⟨_, h⟩
  · cases bad
  obtain ⟨_, _, h⟩ := Then.ok h
  obtain ⟨_, _, h⟩ := Then.ok h
  obtain ⟨_, _, h⟩ := Then.ok h
  rcases h with ⟨_, bad⟩ | ⟨has, h⟩
  · cases bad
  rcases h with ⟨_, bad⟩ | ⟨fine, _⟩
  · cases bad
  cases g : integerVal d (tag 9) with
  | none => exact absurd ⟨made, .inr g⟩ has
  | some n =>
    have e : numberVal d (tag 9) = n := by unfold numberVal; unfold integerVal at g; rw [g]; rfl
    rw [e]
    simp only [BadGroup, g] at fine
    exact Nat.lt_of_not_le fun le => fine (.inl le)

/-- What the loop over a message's fields keeps: their names after the groups', and their numbers. -/
def Keeps (groups : Vec Str) (names numbers : descriptor.schema.table.Table) (fs : Vec descriptor.schema.Column) : Prop :=
  Tabled names (groups.val ++ fs.val.map (·.name)) ∧ NameTables.Numbers numbers (fs.val.map fun f => keyOf f.number)

theorem field_name_short {b gs p e d f} (fit : Fit d) (h : FieldDecl b gs p e d (.Ok f)) :
    DescriptorSize.Short f.name := by
  obtain ⟨name,localName,h⟩ := Then.ok h
  rcases h with ⟨_,bad⟩ | ⟨_,h⟩
  · cases bad
  rcases h with ⟨_,bad⟩ | ⟨_,h⟩
  · cases bad
  obtain ⟨_,_,h⟩ := Then.ok h
  obtain ⟨_,_,h⟩ := Then.ok h
  obtain ⟨_,_,h⟩ := Then.ok h
  rcases h with ⟨_,bad⟩ | ⟨_,h⟩
  · cases bad
  rcases h with ⟨_,bad⟩ | ⟨_,h⟩
  · cases bad
  obtain ⟨_,_,eq⟩ := Then.ok h
  cases eq
  exact local_short fit localName

/-- Taking in one more field, whose name and number must both be new. -/
theorem admit_gives {groups : Vec Str} {names numbers} {fs : Vec descriptor.schema.Column} {f : descriptor.schema.Column} {xs : List Record}
    (keep : Keeps groups names numbers fs) (room : 2 * (groups.val.length + fs.val.length) + 1 < UScalarTy.Usize.size)
    (short : DescriptorSize.Short f.name) {g : core.result.Result Unit descriptor.RegistrationError × descriptor.schema.table.Table →
      Result (ControlFlow (core.slice.iter.Iter Record × descriptor.schema.table.Table × descriptor.schema.table.Table × Vec descriptor.schema.Column) (Ans (Vec descriptor.schema.Column)))}
    (off : ∀ t, g (.Err .DuplicateSymbol, t) = .ok (.done (.Err .DuplicateSymbol)))
    (on : ∀ t, g (.Ok (), t) = (do
      let v ← descriptor.schema.fields.number_key f.number
      let ((_, new), numbers1) ← descriptor.schema.table.Table.insert numbers (alloc.vec.Vec.deref v)
      if new then let w ← alloc.vec.Vec.push fs f
                  .ok (.cont (⟨xs⟩, t, numbers1, w))
      else .ok (.done (.Err .DuplicateSymbol)))) :
    Gives (TurnedAs (fun c s => c.2.2 = s ∧ Keeps groups c.1 c.2.1 s) Eq xs) (descriptor.schema.add_name names f.name .DuplicateSymbol >>= g)
      (Pick ((∃ g ∈ fs.val, g.name = f.name ∨ g.number = f.number) ∨ f.name ∈ groups.val) (Refuse .DuplicateSymbol) (Adds fs f Ok)) := by
  obtain ⟨lists, nums⟩ := keep
  have split : ((∃ g ∈ fs.val, g.name = f.name ∨ g.number = f.number) ∨ f.name ∈ groups.val) ↔
      f.name ∈ groups.val ++ fs.val.map (·.name) ∨ keyOf f.number ∈ fs.val.map fun g => keyOf g.number := by
    simp only [List.mem_append, List.mem_map]
    constructor
    · rintro (⟨g, m, e | e⟩ | m)
      · exact .inl (.inr ⟨g, m, e⟩)
      · exact .inr ⟨g, m, by rw [e]⟩
      · exact .inl (.inl m)
    · rintro ((m | ⟨g, m, e⟩) | ⟨g, m, e⟩)
      · exact .inr m
      · exact .inl ⟨g, m, .inl e⟩
      · exact .inl ⟨g, m, .inr (SchemaDecodeFieldsExact.keyOf_inj e)⟩
  rw [propext split, pick_or]
  refine adding_gives lists (by simp; omega) short (fun t => ⟨_, off t, .err rfl⟩) fun t' lists' _ => ?_
  obtain ⟨v, keyRun, value, brief⟩ := SchemaDecodeFieldsExact.number_key_runs f.number
  rw [on t', ← value]
  refine known keyRun ?_
  by_cases old : v.val ∈ fs.val.map fun g => keyOf g.number
  · obtain ⟨i, run⟩ := NameTables.insert_known nums (alloc.vec.Vec.deref v) old
    rw [pick_true old]
    exact known run (ret (.err rfl))
  · obtain ⟨i, t'', run, grown⟩ := NameTables.insert_new nums (alloc.vec.Vec.deref v) old (by simp; omega) brief
    rw [pick_false old]
    refine known run (push_gives (by omega) fun w hw => ret (.on ⟨rfl, ?_, ?_⟩))
    · rw [hw]; simpa using lists'
    · rw [hw]; simpa [value] using grown

theorem next_gives {base p3} {groups : Vec Str} {all : Vec Record} {members : Vec Std.Usize} {names numbers} {fs : Vec descriptor.schema.Column} {d : Record} {xs} (fit : Fit d)
    (len : members.val.length = groups.val.length)
    (counts : ∀ i : Std.U64, i.val < groups.val.length → ImportOrder.entry members.val i.val = MemberCount i all.val)
    (keep : Keeps groups names numbers fs) (room : 2 * (groups.val.length + fs.val.length) + 1 < UScalarTy.Usize.size) :
    Gives (TurnedAs (fun c s => c.2.2 = s ∧ Keeps groups c.1 c.2.1 s) Eq xs)
      (descriptor.schema.fields.columns_loop.body base p3 groups members ⟨d :: xs⟩ names numbers fs) (NextField base p3 groups all fs d) := by
  refine known rfl (tries (field_gives base groups p3 false fit) (fun f hf => ?_) (by passes))
  refine known (number_known d _) ?_
  conv => arg 3; simp only [then_pick, then_ok']
  have short := field_name_short fit hf
  refine pick_iff (by simp [Synthetic, num, is]) (fun made => ?_) fun _ => ?_
  · have inside := synthetic_group hf made
    have narrow : (UScalar.cast .Usize (numberVal d (tag 9)) : Std.Usize).val = (numberVal d (tag 9)).val :=
      UScalar.cast_val_of_lt _ (Nat.lt_of_lt_of_le (numberVal d (tag 9)).bound (by decide))
    have lt : (UScalar.cast .Usize (numberVal d (tag 9)) : Std.Usize).val < members.val.length := by rw [narrow, len]; exact inside
    have count : members.val[(UScalar.cast .Usize (numberVal d (tag 9)) : Std.Usize).val].val = MemberCount (numberVal d (tag 9)) all.val := by
      rw [← ImportOrder.entry_at lt, ← counts _ inside, narrow]
    refine known (number_known d _) (known rfl (known (ShapeBound.index_eq _ _ lt) ?_))
    by_cases one : MemberCount (numberVal d (tag 9)) all.val = 1
    · refine becomes (ite_eq_right (by simp only [bne_iff_ne, ne_eq, Classical.not_not]; exact UScalar.val_inj (count.trans one))) ?_
      refine Gives.same (admit_gives keep room short (fun _ => rfl) (fun _ => rfl)) fun o => ?_
      exact ⟨fun | .inl ⟨_, _, h⟩ => h | .inr ⟨_, ⟨_, h⟩, _⟩ => (h one).elim, fun h => .inl ⟨(), one, h⟩⟩
    · refine becomes (ite_eq_left (by simp only [bne_iff_ne, ne_eq]; exact fun h => one (count.symm.trans (congrArg (·.val) h)))) ?_
      refine Gives.same (ret (.err rfl) : Gives _ _ (Refuse .InvalidField)) fun o => ?_
      exact ⟨fun | .inl ⟨_, h, _⟩ => (one h).elim | .inr ⟨_, ⟨e, _⟩, h⟩ => e ▸ h, fun h => .inr ⟨_, ⟨rfl, one⟩, h⟩⟩
  · exact admit_gives keep room short (fun _ => rfl) (fun _ => rfl)

theorem fields_gives (base p3) {r : Record} (fit : Fit r) : Gives Eq (descriptor.schema.fields.columns r base p3) (Fields base p3 r) := by
  obtain ⟨c, ec, hc⟩ := Record.count_total r (tag 2)
  refine known ec (pick_iff (by rw [← hc]; exact Iff.rfl) (fun _ => refuses _) fun _ => ?_)
  obtain ⟨none, start, empty⟩ := lists_nothing
  refine known start (tries_as (groups_gives fit empty) (fun c groups listed hg => ?_) (fun c e h => ⟨_, by obtain ⟨_, _⟩ := c; cases h.1; rfl, rfl⟩))
  obtain ⟨_, names⟩ := c
  obtain ⟨rfl, listed⟩ := listed
  refine tries (kids_gives r _) (fun ds hds => ?_) (by passes)
  obtain ⟨members, run, len, counts⟩ := SchemaDecodeFieldsExact.memberships_exact (alloc.vec.Vec.deref ds) (alloc.vec.Vec.len groups)
  rw [alloc.vec.Vec.len_val] at len counts
  refine known run ?_
  have many := kids_count hds
  have cost : allCostAt (tag 2) r.fields.val ≤ 16777216 := Nat.le_trans (SchemaTotalBound.allCostAt_le_allCost ..) fit
  have few := groups_count fit hg
  have wide : 100000000 < UScalarTy.Usize.size := by decide
  refine Gives.same (each_as (body := fun x => descriptor.schema.fields.columns_loop.body base p3 groups members x.1 x.2.1 x.2.2.1 x.2.2.2)
    (fun xs c s => (c.2.2 = s ∧ Keeps groups c.1 c.2.1 s) ∧ s.val.length + xs.length ≤ ds.val.length ∧ ∀ d ∈ xs, Fit d)
    (fun c s inv => ?_) (fun d xs c s inv => ?_) ds.val (names, none, alloc.vec.Vec.new _) (alloc.vec.Vec.new _)
    ⟨⟨rfl, by simpa using listed _ rfl, by simpa [Tabled, NameTables.spellings] using empty⟩, by simp, kids_fit fit hds⟩) fun _ => Iff.rfl
  · obtain ⟨_, _, _⟩ := c; obtain ⟨⟨rfl, _⟩, _⟩ := inv
    exact known rfl (ret (.done rfl))
  · obtain ⟨_, _, _⟩ := c; obtain ⟨⟨rfl, keep⟩, size, fits⟩ := inv
    simp only [List.length_cons] at size
    dsimp only at size keep
    obtain ⟨c, o, e, v, u⟩ := next_gives (xs := xs) (base := base) (p3 := p3) (groups := groups) (all := ds) (members := members) (fits d (by simp)) len counts keep (by omega)
    refine ⟨c, o, e, ?_, u⟩
    cases v with
    | err bad => exact .err bad
    | @on c s rel =>
      refine .on ⟨rel, ?_, fun d m => fits d (by simp [m])⟩
      obtain ⟨_, _, h⟩ := Then.ok ((u _).mpr rfl)
      obtain ⟨_, _, h⟩ := Then.ok h
      rcases h with ⟨_, h⟩ | ⟨_, w, hw, e⟩
      · cases h
      · cases e; rw [hw]; simp; omega

/-! ## Extensions -/

theorem extension_wide {file parent base p3} {s s' : Schema} {d : Record} {k}
    (h : ExtensionDecl file parent base p3 s d (.Ok s')) (w : Wide s (k + 1)) : Wide s' k := by
  obtain ⟨_, _, _, _, h⟩ := Then.ok h
  obtain ⟨_, _, v, hv, e⟩ := Then.ok h
  cases e
  obtain ⟨_, _, _, _, _⟩ := w
  constructor <;> simp [hv] <;> omega

theorem extensions_gives (file : Std.Usize) {parent : Str} (base p3) {r : Record} (n) {s : Schema}
    (hp : parent.bytes.val.length ≤ 4294967296) (fit : Fit r) (w : Wide s (allCostAt n r.fields.val)) :
    Gives Settled (descriptor.schema.fields.Schema.read_extensions s file parent r n base p3)
      (Extensions file parent base p3 r n s) := by
  refine tries (kids_gives r n) (fun ds hds => ?_) (by passes)
  refine each (body := fun x => descriptor.schema.fields.Schema.read_extensions_loop.body file parent base p3 x.1 x.2)
    (fun xs s => Wide s xs.length ∧ ∀ d ∈ xs, Fit d) (fun s _ => known rfl (ret (.done .ok))) (fun d ds s inv => ⟨?_, ?_⟩) _ _
    ⟨w.less (kids_count hds), kids_fit fit hds⟩
  · have good := inv.2 d (by simp)
    refine known rfl (known rfl (tries (field_gives base _ p3 true good) (fun f hf => ?_) (by passes)))
    refine known rfl (named_gives (named_room hp (field_name_short good hf)) fun symbol _ => ?_)
    refine tries (type_gives d _) (fun target _ => push_gives ?_ fun v _ => ret .on) (by passes)
    have := inv.1.extensions; simp only [List.length_cons] at this; exact room (by dsimp only; omega)
  · exact fun s' h => ⟨extension_wide h inv.1, fun d m => inv.2 d (by simp [m])⟩

theorem extensions_wide {file parent base p3 r n s s' k} (h : Extensions file parent base p3 r n s (.Ok s')) (w : Wide s (allCostAt n r.fields.val + k)) :
    Wide s' k := by
  obtain ⟨ds, hds, h⟩ := Then.ok h
  have := Goes.keeps (fun xs s => Wide s (xs.length + k))
    (fun d ds s s' inv h => extension_wide h (inv.less (by simp; omega))) (w.less (by have := kids_count hds; omega)) h
  simpa using this

end AuthzProof.SchemaRules
