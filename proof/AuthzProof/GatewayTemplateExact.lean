module
public import AuthzProof.GatewaySchemaComplete
public import AuthzProof.GatewaySchemaParseFull
public import AuthzProof.GatewaySchemaParseFinal
public import AuthzProof.GatewaySchemaParseExact

/-! Independent exact semantic specification for
    `request.parse_gateway_template_part`. -/

@[expose] public section
open Aeneas.Bounded authz
open AuthzProof.GatewaySchemaFull
open AuthzProof.GatewaySchemaTotal
open AuthzProof.GatewaySchemaComplete
open AuthzProof.GatewaySchemaParseFull
open AuthzProof.GatewaySchemaParseExact
open AuthzProof.GatewaySchemaParseFinal
namespace AuthzProof.GatewayTemplateExact

private theorem slice_eq_of_val_eq {α : Type} {a b : Slice α}
    (h : a.val = b.val) : a = b := by
  cases a with | mk av ah =>
  cases b with | mk bv bh =>
  simp only [Slice.mk.injEq]
  exact h

private theorem gatewayField_eq_of_val_eq {f g : request.GatewayField}
    (hn : f.name.val = g.name.val) (hp : f.path.val = g.path.val) : f = g := by
  cases f with | mk fn fp =>
  cases g with | mk gn gp =>
  simp only [request.GatewayField.mk.injEq]
  exact ⟨slice_eq_of_val_eq hn, slice_eq_of_val_eq hp⟩

noncomputable def listSlice (xs : List Std.U8) : Slice Std.U8 := by
  classical
  exact if h : xs.length < UScalarTy.Usize.size then ⟨xs, h⟩ else ⟨[], by decide⟩

theorem listSlice_val {xs : List Std.U8} (h : xs.length < UScalarTy.Usize.size) :
    (listSlice xs).val = xs := by
  unfold listSlice
  rw [dite_eq_left h]

def firstEqIndex : List Std.U8 → Nat
  | [] => 0
  | b :: bs => if b.val = 61 then 0 else 1 + firstEqIndex bs

def FirstEqSplit (ins before after : List Std.U8) : Prop :=
  before = ins.take (firstEqIndex ins) ∧ after = ins.drop (firstEqIndex ins)

theorem FirstEqSplit_unique {ins before after before' after'}
    (h1 : FirstEqSplit ins before after) (h2 : FirstEqSplit ins before' after') :
    before = before' ∧ after = after' := by
  rcases h1 with ⟨hb1, ha1⟩
  rcases h2 with ⟨hb2, ha2⟩
  exact ⟨hb1.trans hb2.symm, ha1.trans ha2.symm⟩

def SnakeListSpec (xs : List Std.U8) (text : name.Text) : Prop :=
  (Utf8Valid (SnakeFull.SnakeBytes xs) ∧ text.val = SnakeFull.SnakeBytes xs) ∨
    (¬ Utf8Valid (SnakeFull.SnakeBytes xs) ∧ text.val = [])

theorem SnakeListSpec_unique {xs : List Std.U8} {a b : name.Text}
    (ha : SnakeListSpec xs a) (hb : SnakeListSpec xs b) : a = b := by
  rcases ha with ⟨hav, haVal⟩ | ⟨hna, haVal⟩
  · rcases hb with ⟨hbv, hbVal⟩ | ⟨hnb, _⟩
    · exact slice_eq_of_val_eq (haVal.trans hbVal.symm)
    · exact absurd hav hnb
  · rcases hb with ⟨hbv, _⟩ | ⟨_, hbVal⟩
    · exact absurd hbv hna
    · exact slice_eq_of_val_eq (haVal.trans hbVal.symm)

def LiteralListAccepted (p : List Std.U8) : Prop :=
  p ≠ [] ∧ ∀ b ∈ p, ¬ LiteralPart.StructuralByte b

def LiteralOutcome (p : List Std.U8)
    (field : Option request.GatewayField) : Prop :=
  (LiteralListAccepted p ∧ Utf8Valid p ∧
    ∃ (f : request.GatewayField) (lit : name.Text),
      field = some f ∧ f.name.val = [] ∧
        f.path.val = [request.GatewaySegment.Literal lit] ∧ lit.val = p) ∨
  (¬ (LiteralListAccepted p ∧ Utf8Valid p) ∧ field = none)

def BraceOutcome (p : List Std.U8)
    (field : Option request.GatewayField) : Prop :=
  p.length ≥ 2 ∧
    (∃ first, p.head? = some first ∧ first.val = 123) ∧
    (∃ last, p.getLast? = some last ∧ last.val = 125) ∧
    let inside := (p.drop 1).take (p.length - 2)
    ∃ before after name1,
      FirstEqSplit inside before after ∧
      SnakeListSpec before name1 ∧
      DottedPathFull.GoodSegments (DottedPathFull.SplitDots before) false ∧
      name1.val ≠ [] ∧
      ((after = [] ∧
          ∃ f : request.GatewayField,
            field = some f ∧ f.name = name1 ∧
              f.path.val = [request.GatewaySegment.Single]) ∨
        (∃ tail : List Std.U8,
          after = (⟨61, by decide⟩ : Std.U8) :: tail ∧
          ∃ o : Option (alloc.vec.Vec request.GatewaySegment),
            PathExact.GatewayPathSpec (listSlice tail) o ∧
            match o with
            | none => field = none
            | some v =>
                ∃ f : request.GatewayField,
                  field = some f ∧ f.name = name1 ∧ f.path = v))

def PartList (stem : Slice Std.U8) (start finish : Std.Usize) : List Std.U8 :=
  (stem.val.drop start.val).take (finish.val - start.val)

def TemplatePartSpec (stem : Slice Std.U8) (start finish : Std.Usize)
    (field : Option request.GatewayField) : Prop :=
  (finish.val = start.val ∧ field = none) ∨
    (start.val < finish.val ∧ finish.val ≤ stem.val.length ∧
      let p := PartList stem start finish
      ∃ first rest, p = first :: rest ∧
        ((first.val = 123 ∧ BraceOutcome p field) ∨
          (first.val ≠ 123 ∧ LiteralOutcome p field)))

theorem BraceOutcome_unique {p : List Std.U8}
    {f1 f2 : Option request.GatewayField}
    (h1 : BraceOutcome p f1) (h2 : BraceOutcome p f2) : f1 = f2 := by
  rcases h1 with ⟨_, _, _, before1, after1, name1, hsplit1, hsnake1, hdot1,
    hne1, hafter1⟩
  rcases h2 with ⟨_, _, _, before2, after2, name2, hsplit2, hsnake2, hdot2,
    hne2, hafter2⟩
  obtain ⟨hb, ha⟩ := FirstEqSplit_unique hsplit1 hsplit2
  subst hb
  subst ha
  have hname : name1 = name2 := SnakeListSpec_unique hsnake1 hsnake2
  subst hname
  rcases hafter1 with ⟨hempty1, f1', hfield1, hname1, hpath1⟩ |
    ⟨tail1, htail1, o1, hpathSpec1, hmatch1⟩
  · rcases hafter2 with ⟨hempty2, f2', hfield2, hname2, hpath2⟩ |
      ⟨tail2, htail2, o2, hpathSpec2, hmatch2⟩
    · rw [hfield1, hfield2]
      congr 1
      exact gatewayField_eq_of_val_eq
        (by rw [hname1, hname2])
        (by rw [hpath1, hpath2])
    · rw [hempty1] at htail2
      cases htail2
  · rcases hafter2 with ⟨hempty2, _, _, _, _⟩ |
      ⟨tail2, htail2, o2, hpathSpec2, hmatch2⟩
    · rw [hempty2] at htail1
      cases htail1
    · have htail : tail1 = tail2 := by
        have hcons : (⟨61, by decide⟩ : Std.U8) :: tail1 =
            (⟨61, by decide⟩ : Std.U8) :: tail2 := htail1.symm.trans htail2
        exact (List.cons.inj hcons).2
      subst htail
      have hpathEq : o1 = o2 :=
        PathExact.GatewayPathSpec_unique (listSlice tail1) hpathSpec1 hpathSpec2
      subst hpathEq
      cases o1 with
      | none =>
        rw [hmatch1, hmatch2]
      | some v =>
        rcases hmatch1 with ⟨f1', hf1, hn1, hp1⟩
        rcases hmatch2 with ⟨f2', hf2, hn2, hp2⟩
        rw [hf1, hf2]
        congr 1
        exact gatewayField_eq_of_val_eq
          (by rw [hn1, hn2])
          (by rw [hp1, hp2])

theorem LiteralOutcome_unique {p : List Std.U8}
    {f1 f2 : Option request.GatewayField}
    (h1 : LiteralOutcome p f1) (h2 : LiteralOutcome p f2) : f1 = f2 := by
  rcases h1 with ⟨hacc1, huv1, f1', lit1, hf1, hn1, hp1, hl1⟩ |
    ⟨hnone1, hf1⟩
  · rcases h2 with ⟨hacc2, huv2, f2', lit2, hf2, hn2, hp2, hl2⟩ |
      ⟨hnone2, hf2⟩
    · rw [hf1, hf2]
      congr 1
      have hlit : lit1 = lit2 := slice_eq_of_val_eq (hl1.trans hl2.symm)
      exact gatewayField_eq_of_val_eq
        (by rw [hn1, hn2])
        (by rw [hp1, hp2, hlit])
    · exact absurd ⟨hacc1, huv1⟩ hnone2
  · rcases h2 with ⟨hacc2, huv2, _, _, _, _, _, _⟩ | ⟨_, hf2⟩
    · exact absurd ⟨hacc2, huv2⟩ hnone1
    · rw [hf1, hf2]

theorem TemplatePartSpec_unique (stem : Slice Std.U8) (start finish : Std.Usize)
    {f1 f2 : Option request.GatewayField}
    (h1 : TemplatePartSpec stem start finish f1)
    (h2 : TemplatePartSpec stem start finish f2) : f1 = f2 := by
  rcases h1 with ⟨heq1, hf1⟩ | ⟨hlt1, hle1, first1, rest1, hp1, hbr1⟩
  · rcases h2 with ⟨heq2, hf2⟩ | ⟨hlt2, _, _, _, _, _⟩
    · rw [hf1, hf2]
    · omega
  · rcases h2 with ⟨heq2, _⟩ | ⟨hlt2, hle2, first2, rest2, hp2, hbr2⟩
    · omega
    · have hfirst : first1 = first2 := by
        have hcons := hp1.symm.trans hp2
        exact (List.cons.inj hcons).1
      subst hfirst
      rcases hbr1 with ⟨hbrace1, hout1⟩ | ⟨hnot1, hout1⟩
      · rcases hbr2 with ⟨hbrace2, hout2⟩ | ⟨hnot2, _⟩
        · exact BraceOutcome_unique hout1 hout2
        · exact absurd hbrace1 hnot2
      · rcases hbr2 with ⟨hbrace2, _⟩ | ⟨hnot2, hout2⟩
        · exact absurd hbrace2 hnot1
        · exact LiteralOutcome_unique hout1 hout2

end AuthzProof.GatewayTemplateExact
