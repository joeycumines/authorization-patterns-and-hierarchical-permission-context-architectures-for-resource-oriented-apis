module
public import AuthzProof.FieldReads

/-! Reading messages gives exactly the messages declared, at every depth. -/

@[expose] public section
open Aeneas.Bounded authz
open AuthzProof.SchemaDecodeExact (Qualified InheritMeaning)
open AuthzProof.SchemaDecodeFieldsExact (integerVal numberVal CheckSymbolMeaning SyntheticMeaning)
open AuthzProof.SchemaTotalBound (allCost allCostAt levelBudget declBudget)

namespace AuthzProof.SchemaRules
open Gives DescriptorSize
variable {γ : Type}

/-! ## A message's fields -/

theorem groups_gives (r : Record) : Gives Eq (descriptor.schema.fields.oneofs r) (Groups r) := by
  refine tries (kids_gives r _) (fun ds _ => ?_) (by passes)
  refine each (body := fun x => descriptor.schema.fields.oneofs_loop.body x.1 x.2)
    (fun xs v => v.val.length + xs.length < UScalarTy.Usize.size) (fun vs _ => known rfl (ret (.done rfl)))
    (fun d ds vs inv => ⟨?_, ?_⟩) _ _ (by simpa using ds.bound)
  · refine known rfl (tries (local_gives d) (fun name _ => known (containsString _ _) (pick_known (fun _ => ret (.err rfl)) fun _ => ?_)) (by passes))
    refine push_gives ?_ fun w _ => ret .on
    simp only [List.length_cons] at inv ⊢; omega
  · intro s' h
    obtain ⟨_, _, h⟩ := Then.ok h
    rcases h with ⟨_, h⟩ | ⟨_, w, hw, e⟩
    · cases h
    · cases e; rw [hw]; simp at inv ⊢; omega

theorem synthetic_gives {fs : Slice Record} (i) (room : fs.val.length < 2147483648) :
    Gives Eq (descriptor.schema.fields.synthetic_membership fs i) (SyntheticMeaning fs i) :=
  of_iff ((SchemaDecodeFieldsExact.synthetic_membership_total fs i room).imp fun _ h => h.1)
    (SchemaDecodeFieldsExact.synthetic_membership_exact fs i room)

theorem duplicate_known (fs : Slice descriptor.schema.Column) (f) : ∃ b, descriptor.schema.fields.duplicate_column fs f = .ok b ∧
    (b = true ↔ ∃ g ∈ fs.val, g.name = f.name ∨ g.number = f.number) := SchemaDecodeFieldsExact.duplicate_column_total fs f

theorem next_gives {base p3} {groups : Vec Str} {all : Vec Record} {fs : Vec descriptor.schema.Column} {d : Record} {xs} (fit : Fit d)
    (few : all.val.length < 2147483648) (room : fs.val.length + 1 < UScalarTy.Usize.size) :
    Gives (Turned Eq xs) (descriptor.schema.fields.columns_loop.body base p3 groups all ⟨d :: xs⟩ fs) (NextField base p3 groups all fs d) := by
  refine known rfl (tries (field_gives base groups p3 false fit) (fun f _ => ?_) (by passes))
  obtain ⟨b, eb, hb⟩ := duplicate_known fs f
  refine known (number_known d _) ?_
  conv => arg 3; simp only [then_pick, then_ok', pick_or]
  refine pick_iff (by simp [Synthetic, num, is]) (fun _ => ?_) fun _ => ?_
  · refine known (number_known d _) (tries (synthetic_gives _ few) (fun _ _ => ?_) (by passes))
    refine known eb (pick_iff hb (fun _ => ret (.err rfl)) fun _ => known (containsString _ _) (pick_known (fun _ => ret (.err rfl)) fun _ => ?_))
    exact push_gives room fun w _ => ret .on
  · refine known eb (pick_iff hb (fun _ => ret (.err rfl)) fun _ => known (containsString _ _) (pick_known (fun _ => ret (.err rfl)) fun _ => ?_))
    exact push_gives room fun w _ => ret .on

theorem fields_gives (base p3) {r : Record} (fit : Fit r) : Gives Eq (descriptor.schema.fields.columns r base p3) (Fields base p3 r) := by
  obtain ⟨c, ec, hc⟩ := Record.count_total r (tag 2)
  refine known ec (pick_iff (by rw [← hc]; exact Iff.rfl) (fun _ => refuses _) fun _ => ?_)
  refine tries (groups_gives r) (fun groups _ => ?_) (by passes)
  refine tries (kids_gives r _) (fun ds hds => ?_) (by passes)
  have few : ds.val.length < 2147483648 := by
    have := kids_count hds; have := SchemaTotalBound.allCostAt_le_allCost (tag 2) r.fields.val; unfold Fit at fit; omega
  refine each (body := fun x => descriptor.schema.fields.columns_loop.body base p3 groups ds x.1 x.2)
    (fun xs v => v.val.length + xs.length < UScalarTy.Usize.size ∧ ∀ d ∈ xs, Fit d) (fun vs _ => known rfl (ret (.done rfl)))
    (fun d xs vs inv => ⟨?_, ?_⟩) _ _ ⟨by simpa using ds.bound, kids_fit fit hds⟩
  · refine next_gives (inv.2 d (by simp)) few ?_
    have := inv.1; simp only [List.length_cons] at this; dsimp only; omega
  · intro s' h
    obtain ⟨_, _, h⟩ := Then.ok h
    obtain ⟨_, _, h⟩ := Then.ok h
    rcases h with ⟨_, h⟩ | ⟨_, w, hw, e⟩
    · cases h
    · cases e; exact ⟨by rw [hw]; have := inv.1; simp at this ⊢; omega, fun d m => inv.2 d (by simp [m])⟩

/-! ## Extensions -/

theorem extension_wide {file parent base p3} {s s' : Schema} {d : Record} {k}
    (h : ExtensionDecl file parent base p3 s d (.Ok s')) (w : Wide s (k + 1)) : Wide s' k := by
  obtain ⟨_, _, _, _, h⟩ := Then.ok h
  obtain ⟨_, _, v, hv, e⟩ := Then.ok h
  cases e
  obtain ⟨_, _, _, _, _⟩ := w
  constructor <;> simp [hv] <;> omega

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
