module
public import AuthzProof.GatewayTemplateBrace
public import AuthzProof.GatewayTemplateLiteral
public import AuthzProof.GatewayTemplateMain

/-! Exact bidirectional specification for
    `request.parse_gateway_template_part`, including the malformed-brace
    refusal branches omitted by `TemplatePartSpec`/`BraceOutcome` for `none`. -/

@[expose] public section
open Aeneas.Bounded authz
open AuthzProof.GatewaySchemaFull
open AuthzProof.GatewaySchemaTotal
open AuthzProof.GatewaySchemaComplete
open AuthzProof.GatewaySchemaParseFull
open AuthzProof.GatewaySchemaParseExact
open AuthzProof.GatewaySchemaParseFinal
open AuthzProof.GatewayTemplateExact
open AuthzProof.GatewayTemplateProof
open AuthzProof.GatewayTemplateMain
open AuthzProof.GatewayTemplateFull
open AuthzProof.GatewayTemplateLiteral
open AuthzProof.GatewayTemplateBrace
namespace AuthzProof.GatewayTemplateIff

private theorem slice_eq_of_val_eq {α : Type} {a b : Slice α}
    (h : a.val = b.val) : a = b := by
  cases a with | mk av ah =>
  cases b with | mk bv bh =>
  simp only [Slice.mk.injEq]
  exact h

private theorem uscalar_eq_of_val_eq {t : UScalarTy} {a b : UScalar t}
    (h : a.val = b.val) : a = b := UScalar.val_inj h

private theorem gatewayField_eq_of_val_eq {f g : request.GatewayField}
    (hn : f.name.val = g.name.val) (hp : f.path.val = g.path.val) : f = g := by
  cases f with | mk fn fp =>
  cases g with | mk gn gp =>
  simp only [request.GatewayField.mk.injEq]
  exact ⟨slice_eq_of_val_eq hn, slice_eq_of_val_eq hp⟩

private theorem lit61_eq (b : Std.U8) (h : b.val = 61) :
    b = (⟨61, by decide⟩ : Std.U8) := UScalar.val_inj h

private theorem uscalar_bne_eq_true_iff {t : UScalarTy} (a b : UScalar t) :
    (a != b) = true ↔ a.val ≠ b.val := by
  rw [bne_iff_ne]
  constructor
  · intro h hv; exact h (UScalar.val_inj hv)
  · intro hv h; exact hv (congrArg UScalar.val h)

private theorem getLast?_eq_some_last {α : Type} {xs : List α}
    (hpos : 0 < xs.length) :
    xs.getLast? = some (xs[xs.length - 1]'(by omega)) := by
  induction xs with
  | nil => simp at hpos
  | cons a as ih =>
    cases as with
    | nil => rfl
    | cons b bs =>
      have hpos' : 0 < (b :: bs).length := by simp
      have hrec := ih hpos'
      simpa using hrec

/-- Brace-head prefix condition. -/
def BraceHead (p : List Std.U8) : Prop :=
  ∃ first, p.head? = some first ∧ first.val = 123

/-- Both delimiters are present; `p.length ≥ 1` follows from the head. -/
def BraceWellFormed (p : List Std.U8) : Prop :=
  p.length ≥ 2 ∧ BraceHead p ∧
    ∃ last, p.getLast? = some last ∧ last.val = 125

def BraceInside (p : List Std.U8) : List Std.U8 :=
  (p.drop 1).take (p.length - 2)

/-- Successful brace-field outcomes. -/
def BraceSomeOutcome (p : List Std.U8) (f : request.GatewayField) : Prop :=
  BraceWellFormed p ∧
  ∃ before after name1,
    FirstEqSplit (BraceInside p) before after ∧
    SnakeListSpec before name1 ∧
    DottedPathFull.GoodSegments (DottedPathFull.SplitDots before) false ∧
    name1.val ≠ [] ∧
    ((after = [] ∧ f.name = name1 ∧
        f.path.val = [request.GatewaySegment.Single]) ∨
      (∃ tail : List Std.U8,
        after = (⟨61, by decide⟩ : Std.U8) :: tail ∧
        ∃ v : alloc.vec.Vec request.GatewaySegment,
          PathExact.GatewayPathSpec (listSlice tail) (some v) ∧
          f.name = name1 ∧ f.path = v))

/-- All refusal (`none`) outcomes of the brace branch, including malformed
    delimiters, a rejected dotted name, an empty snake name, and a rejected
    nonempty dotted path. -/
def BraceNoneOutcome (p : List Std.U8) : Prop :=
  BraceHead p ∧
    (p.length < 2 ∨
      (p.length ≥ 2 ∧ ∃ last, p.getLast? = some last ∧ last.val ≠ 125) ∨
      (BraceWellFormed p ∧
        ∃ before after name1,
          FirstEqSplit (BraceInside p) before after ∧
          SnakeListSpec before name1 ∧
          ((¬ DottedPathFull.GoodSegments (DottedPathFull.SplitDots before) false) ∨
            (DottedPathFull.GoodSegments (DottedPathFull.SplitDots before) false ∧
              name1.val = []) ∨
            (DottedPathFull.GoodSegments (DottedPathFull.SplitDots before) false ∧
              name1.val ≠ [] ∧
              ∃ tail : List Std.U8,
                after = (⟨61, by decide⟩ : Std.U8) :: tail ∧
                PathExact.GatewayPathSpec (listSlice tail) none))))

def BraceOptionOutcome (p : List Std.U8)
    (o : Option request.GatewayField) : Prop :=
  match o with
  | none => BraceNoneOutcome p
  | some f => BraceSomeOutcome p f

def TemplatePartSomeSpec (stem : Slice Std.U8) (start finish : Std.Usize)
    (f : request.GatewayField) : Prop :=
  start.val < finish.val ∧ finish.val ≤ stem.val.length ∧
    let p := PartList stem start finish
    ∃ first rest, p = first :: rest ∧
      ((first.val = 123 ∧ BraceSomeOutcome p f) ∨
        (first.val ≠ 123 ∧ LiteralOutcome p (some f)))

def TemplatePartNoneSpec (stem : Slice Std.U8) (start finish : Std.Usize) : Prop :=
  (finish.val = start.val) ∨
    (start.val < finish.val ∧ finish.val ≤ stem.val.length ∧
      let p := PartList stem start finish
      ∃ first rest, p = first :: rest ∧
        ((first.val = 123 ∧ BraceNoneOutcome p) ∨
          (first.val ≠ 123 ∧ LiteralOutcome p none)))

private theorem braceSomeOutcome_to_braceOutcome {p : List Std.U8}
    {f : request.GatewayField} (h : BraceSomeOutcome p f) :
    BraceOutcome p (some f) := by
  unfold BraceSomeOutcome BraceWellFormed BraceHead at h
  rcases h with ⟨⟨hlen, ⟨first, hhead, hfirst⟩, ⟨last, hlast, hlastv⟩⟩,
    before, after, name1, hsplit, hsnake, hgood, hname, hcase⟩
  unfold BraceOutcome
  dsimp only
  refine ⟨hlen, ⟨first, hhead, hfirst⟩, ⟨last, hlast, hlastv⟩,
    before, after, name1, ?_, hsnake, hgood, hname, ?_⟩
  · change FirstEqSplit ((p.drop 1).take (p.length - 2)) before after
    exact hsplit
  · rcases hcase with ⟨hafter, hfn, hfp⟩ |
      ⟨tail, hafter, v, hpath, hfn, hfp⟩
    · exact Or.inl ⟨hafter, f, rfl, hfn, hfp⟩
    · exact Or.inr ⟨tail, hafter, some v, hpath, ⟨f, rfl, hfn, hfp⟩⟩

private theorem braceSomeOutcome_iff_components
    {p inside : List Std.U8} {f : request.GatewayField}
    {first last : Std.U8} {before after : List Std.U8} {name1 : name.Text}
    (hlen : p.length ≥ 2)
    (hhead : p.head? = some first) (hfirst : first.val = 123)
    (hlast : p.getLast? = some last) (hlastv : last.val = 125)
    (hinside : inside = (p.drop 1).take (p.length - 2))
    (hsplit : FirstEqSplit inside before after)
    (hsnake : SnakeListSpec before name1)
    (hgood : DottedPathFull.GoodSegments (DottedPathFull.SplitDots before) false)
    (hname : name1.val ≠ []) :
    BraceOutcome p (some f) ↔ BraceSomeOutcome p f := by
  have hh := braceOutcome_iff_of_components (field := some f)
    hlen hhead hfirst hlast hlastv hinside hsplit hsnake hgood hname
  constructor
  · intro hb
    have hr := hh.mp hb
    unfold BraceSomeOutcome BraceWellFormed BraceHead
    refine ⟨⟨hlen, ⟨first, hhead, hfirst⟩, ⟨last, hlast, hlastv⟩⟩,
      before, after, name1, ?_, hsnake, hgood, hname, ?_⟩
    · change FirstEqSplit ((p.drop 1).take (p.length - 2)) before after
      rw [← hinside]
      exact hsplit
    · rcases hr with ⟨hafter, f', hfield, hfn, hfp⟩ |
        ⟨tail, hafter, o, hpath, hmatch⟩
      · have hff : f' = f := (Option.some.inj hfield).symm
        rw [hff] at hfn hfp
        exact Or.inl ⟨hafter, hfn, hfp⟩
      · cases o with
        | none => simp at hmatch
        | some v =>
          simp only at hmatch
          rcases hmatch with ⟨f', hfield, hfn, hfp⟩
          have hff : f' = f := (Option.some.inj hfield).symm
          rw [hff] at hfn hfp
          exact Or.inr ⟨tail, hafter, v, hpath, hfn, hfp⟩
  · intro h
    exact braceSomeOutcome_to_braceOutcome h

private theorem braceOutcome_none_iff_components
    {p inside : List Std.U8}
    {first last : Std.U8} {before after : List Std.U8} {name1 : name.Text}
    (hlen : p.length ≥ 2)
    (hhead : p.head? = some first) (hfirst : first.val = 123)
    (hlast : p.getLast? = some last) (hlastv : last.val = 125)
    (hinside : inside = (p.drop 1).take (p.length - 2))
    (hsplit : FirstEqSplit inside before after)
    (hsnake : SnakeListSpec before name1)
    (hgood : DottedPathFull.GoodSegments (DottedPathFull.SplitDots before) false)
    (hname : name1.val ≠ []) :
    BraceOutcome p none ↔
      ∃ tail : List Std.U8,
        after = (⟨61, by decide⟩ : Std.U8) :: tail ∧
          PathExact.GatewayPathSpec (listSlice tail) none := by
  rw [braceOutcome_iff_of_components (field := none)
    hlen hhead hfirst hlast hlastv hinside hsplit hsnake hgood hname]
  constructor
  · rintro (⟨_, f, hf, _⟩ | ⟨tail, hafter, o, hpath, hmatch⟩)
    · cases hf
    · cases o with
      | none => exact ⟨tail, hafter, hpath⟩
      | some v =>
        rcases hmatch with ⟨f, hf, _, _⟩
        cases hf
  · rintro ⟨tail, hafter, hpath⟩
    exact Or.inr ⟨tail, hafter, none, hpath, rfl⟩

private theorem braceSomeOutcome_unique {p : List Std.U8}
    {f1 f2 : request.GatewayField}
    (h1 : BraceSomeOutcome p f1) (h2 : BraceSomeOutcome p f2) : f1 = f2 := by
  have heq := BraceOutcome_unique
    (braceSomeOutcome_to_braceOutcome h1)
    (braceSomeOutcome_to_braceOutcome h2)
  exact Option.some.inj heq

private theorem braceSomeOutcome_not_braceNoneOutcome {p : List Std.U8}
    {f : request.GatewayField} (hs : BraceSomeOutcome p f) :
    ¬ BraceNoneOutcome p := by
  intro hn
  unfold BraceSomeOutcome BraceWellFormed BraceHead at hs
  rcases hs with ⟨⟨hlen1, ⟨first1, hhead1, hfirst1⟩, ⟨last1, hlast1, hlastv1⟩⟩,
    before1, after1, name1, hsplit1, hsnake1, hgood1, hname1, hcase1⟩
  unfold BraceNoneOutcome BraceWellFormed BraceHead at hn
  rcases hn with ⟨⟨first2, hhead2, hfirst2⟩, hnone⟩
  rcases hnone with hlt |
    ⟨hlen2, last2, hlast2, hlastne⟩ |
    ⟨⟨hlen2, _, _⟩, before2, after2, name2, hsplit2, hsnake2, hbad⟩
  · omega
  · have hlastEq : last1 = last2 :=
      Option.some.inj (hlast1.symm.trans hlast2)
    exact hlastne (by rw [← hlastEq]; exact hlastv1)
  · obtain ⟨hbefore, hafter⟩ := FirstEqSplit_unique hsplit1 hsplit2
    have hsnake2' : SnakeListSpec before1 name2 := by
      rwa [← hbefore] at hsnake2
    have hnameEq : name1 = name2 := SnakeListSpec_unique hsnake1 hsnake2'
    have hgood2 : DottedPathFull.GoodSegments
        (DottedPathFull.SplitDots before2) false := by
      rw [← hbefore]
      exact hgood1
    rcases hbad with hngood |
      ⟨_, hname2empty⟩ |
      ⟨_, hname2ne, tail2, hafter2, hpathNone⟩
    · exact hngood hgood2
    · exact hname1 (by rw [hnameEq]; exact hname2empty)
    · rcases hcase1 with ⟨hafter1, _, _⟩ |
        ⟨tail1, hafter1, v, hpathSome, _, _⟩
      · have hcons : ([] : List Std.U8) =
            (⟨61, by decide⟩ : Std.U8) :: tail2 := by
          rw [← hafter1, hafter, hafter2]
        cases hcons
      · have htailEq : tail1 = tail2 := by
          have hcons : (⟨61, by decide⟩ : Std.U8) :: tail1 =
              (⟨61, by decide⟩ : Std.U8) :: tail2 := by
            rw [← hafter1, hafter, hafter2]
          exact (List.cons.inj hcons).2
        rw [← htailEq] at hpathNone
        have hbadPath := PathExact.GatewayPathSpec_unique
          (listSlice tail1) hpathSome hpathNone
        cases hbadPath

private theorem braceNoneOutcome_len_lt {p : List Std.U8} {first : Std.U8}
    (hhead : p.head? = some first) (hfirst : first.val = 123)
    (hlt : p.length < 2) : BraceNoneOutcome p := by
  unfold BraceNoneOutcome BraceHead
  exact ⟨⟨first, hhead, hfirst⟩, Or.inl hlt⟩

private theorem braceNoneOutcome_last_ne {p : List Std.U8}
    {first last : Std.U8}
    (hhead : p.head? = some first) (hfirst : first.val = 123)
    (hlen : p.length ≥ 2) (hlast : p.getLast? = some last)
    (hlastne : last.val ≠ 125) : BraceNoneOutcome p := by
  unfold BraceNoneOutcome BraceHead
  exact ⟨⟨first, hhead, hfirst⟩,
    Or.inr (Or.inl ⟨hlen, last, hlast, hlastne⟩)⟩

private theorem braceNoneOutcome_valid {p : List Std.U8}
    {first last : Std.U8} {before after : List Std.U8} {name1 : name.Text}
    (hlen : p.length ≥ 2)
    (hhead : p.head? = some first) (hfirst : first.val = 123)
    (hlast : p.getLast? = some last) (hlastv : last.val = 125)
    (hsplit : FirstEqSplit (BraceInside p) before after)
    (hsnake : SnakeListSpec before name1)
    (hbad : ¬ DottedPathFull.GoodSegments
          (DottedPathFull.SplitDots before) false ∨
        (DottedPathFull.GoodSegments (DottedPathFull.SplitDots before) false ∧
          name1.val = []) ∨
        (DottedPathFull.GoodSegments (DottedPathFull.SplitDots before) false ∧
          name1.val ≠ [] ∧
          ∃ tail : List Std.U8,
            after = (⟨61, by decide⟩ : Std.U8) :: tail ∧
            PathExact.GatewayPathSpec (listSlice tail) none)) :
    BraceNoneOutcome p := by
  unfold BraceNoneOutcome BraceWellFormed BraceHead
  refine ⟨⟨first, hhead, hfirst⟩, Or.inr (Or.inr ⟨?_, ?_⟩)⟩
  · exact ⟨hlen, ⟨first, hhead, hfirst⟩, ⟨last, hlast, hlastv⟩⟩
  · exact ⟨before, after, name1, hsplit, hsnake, hbad⟩

private theorem braceSomeOutcome_single {p : List Std.U8}
    {first last : Std.U8} {before after : List Std.U8} {name1 : name.Text}
    {f : request.GatewayField}
    (hlen : p.length ≥ 2)
    (hhead : p.head? = some first) (hfirst : first.val = 123)
    (hlast : p.getLast? = some last) (hlastv : last.val = 125)
    (hsplit : FirstEqSplit (BraceInside p) before after)
    (hsnake : SnakeListSpec before name1)
    (hgood : DottedPathFull.GoodSegments
      (DottedPathFull.SplitDots before) false)
    (hname : name1.val ≠ []) (hafter : after = [])
    (hfn : f.name = name1)
    (hfp : f.path.val = [request.GatewaySegment.Single]) :
    BraceSomeOutcome p f := by
  unfold BraceSomeOutcome BraceWellFormed BraceHead
  refine ⟨⟨hlen, ⟨first, hhead, hfirst⟩, ⟨last, hlast, hlastv⟩⟩,
    before, after, name1, hsplit, hsnake, hgood, hname, Or.inl ⟨hafter, hfn, hfp⟩⟩

private theorem braceSomeOutcome_path {p : List Std.U8}
    {first last : Std.U8} {before after : List Std.U8} {name1 : name.Text}
    {f : request.GatewayField} {tail : List Std.U8}
    {v : alloc.vec.Vec request.GatewaySegment}
    (hlen : p.length ≥ 2)
    (hhead : p.head? = some first) (hfirst : first.val = 123)
    (hlast : p.getLast? = some last) (hlastv : last.val = 125)
    (hsplit : FirstEqSplit (BraceInside p) before after)
    (hsnake : SnakeListSpec before name1)
    (hgood : DottedPathFull.GoodSegments
      (DottedPathFull.SplitDots before) false)
    (hname : name1.val ≠ [])
    (hafter : after = (⟨61, by decide⟩ : Std.U8) :: tail)
    (hpath : PathExact.GatewayPathSpec (listSlice tail) (some v))
    (hfn : f.name = name1) (hfp : f.path = v) :
    BraceSomeOutcome p f := by
  unfold BraceSomeOutcome BraceWellFormed BraceHead
  refine ⟨⟨hlen, ⟨first, hhead, hfirst⟩, ⟨last, hlast, hlastv⟩⟩,
    before, after, name1, hsplit, hsnake, hgood, hname,
    Or.inr ⟨tail, hafter, v, hpath, hfn, hfp⟩⟩

private theorem ok_none_iff_braceOutcome {p : List Std.U8}
    {o : Option request.GatewayField} (h : BraceNoneOutcome p) :
    ((Result.ok (none : Option request.GatewayField) : Result (Option request.GatewayField)) =
      Result.ok o) ↔ BraceOptionOutcome p o := by
  cases o with
  | none =>
    unfold BraceOptionOutcome
    exact ⟨fun _ => h, fun _ => rfl⟩
  | some f =>
    unfold BraceOptionOutcome
    constructor
    · intro he; cases he
    · intro hs
      exact False.elim ((braceSomeOutcome_not_braceNoneOutcome hs) h)

private theorem ok_some_iff_braceOutcome {p : List Std.U8}
    {field : request.GatewayField} (h : BraceSomeOutcome p field)
    (o : Option request.GatewayField) :
    ((Result.ok (some field) : Result (Option request.GatewayField)) =
      Result.ok o) ↔ BraceOptionOutcome p o := by
  cases o with
  | none =>
    unfold BraceOptionOutcome
    constructor
    · intro he; cases he
    · intro hn
      exact False.elim ((braceSomeOutcome_not_braceNoneOutcome h) hn)
  | some f =>
    unfold BraceOptionOutcome
    constructor
    · intro he
      have hf : field = f := Option.some.inj (Result.ok.inj he)
      rw [← hf]
      exact h
    · intro hf
      have hEq : field = f := braceSomeOutcome_unique h hf
      rw [hEq]

private theorem option_none_eq_iff_braceOutcome {p : List Std.U8}
    {o : Option request.GatewayField} (h : BraceNoneOutcome p) :
    ((none : Option request.GatewayField) = o) ↔ BraceOptionOutcome p o := by
  cases o with
  | none =>
    unfold BraceOptionOutcome
    exact ⟨fun _ => h, fun _ => rfl⟩
  | some f =>
    unfold BraceOptionOutcome
    constructor
    · intro he; cases he
    · intro hs
      exact False.elim ((braceSomeOutcome_not_braceNoneOutcome hs) h)

private theorem head_eq_some_of_cons {p : List Std.U8} {first : Std.U8}
    (rest : List Std.U8) (h : p = first :: rest) :
    p.head? = some first := by
  rw [h]
  rfl

private theorem templatePartSomeSpec_iff_brace
    (stem : Slice Std.U8) (start finish : Std.Usize)
    (hstartLt : start.val < finish.val)
    (hfinish : finish.val ≤ stem.val.length)
    (first : Std.U8) (rest : List Std.U8)
    (hpartList : PartList stem start finish = first :: rest)
    (hfirst : first.val = 123) (f : request.GatewayField) :
    TemplatePartSomeSpec stem start finish f ↔
      BraceSomeOutcome (PartList stem start finish) f := by
  constructor
  · intro hspec
    unfold TemplatePartSomeSpec at hspec
    rcases hspec with ⟨_, _, hspec⟩
    dsimp only at hspec
    rcases hspec with ⟨first', rest', hp', hbr⟩
    have hheadEq : first' = first :=
      (List.cons.inj (hp'.symm.trans hpartList)).1
    rw [hheadEq] at hbr
    rcases hbr with ⟨_, hbrace⟩ | ⟨hnot, _⟩
    · exact hbrace
    · exact absurd hfirst hnot
  · intro hbrace
    unfold TemplatePartSomeSpec
    exact ⟨hstartLt, hfinish, first, rest, hpartList,
      Or.inl ⟨hfirst, hbrace⟩⟩

private theorem templatePartSomeSpec_iff_literal
    (stem : Slice Std.U8) (start finish : Std.Usize)
    (hstartLt : start.val < finish.val)
    (hfinish : finish.val ≤ stem.val.length)
    (first : Std.U8) (rest : List Std.U8)
    (hpartList : PartList stem start finish = first :: rest)
    (hfirst : first.val ≠ 123) (f : request.GatewayField) :
    TemplatePartSomeSpec stem start finish f ↔
      LiteralOutcome (PartList stem start finish) (some f) := by
  constructor
  · intro hspec
    unfold TemplatePartSomeSpec at hspec
    rcases hspec with ⟨_, _, hspec⟩
    dsimp only at hspec
    rcases hspec with ⟨first', rest', hp', hbr⟩
    have hheadEq : first' = first :=
      (List.cons.inj (hp'.symm.trans hpartList)).1
    rw [hheadEq] at hbr
    rcases hbr with ⟨h123, _⟩ | ⟨_, hlit⟩
    · exact absurd h123 hfirst
    · exact hlit
  · intro hlit
    unfold TemplatePartSomeSpec
    exact ⟨hstartLt, hfinish, first, rest, hpartList,
      Or.inr ⟨hfirst, hlit⟩⟩

private theorem templatePartNoneSpec_iff_brace
    (stem : Slice Std.U8) (start finish : Std.Usize)
    (hstartLt : start.val < finish.val)
    (hfinish : finish.val ≤ stem.val.length)
    (first : Std.U8) (rest : List Std.U8)
    (hpartList : PartList stem start finish = first :: rest)
    (hfirst : first.val = 123) :
    TemplatePartNoneSpec stem start finish ↔
      BraceNoneOutcome (PartList stem start finish) := by
  constructor
  · intro hspec
    unfold TemplatePartNoneSpec at hspec
    rcases hspec with hEmpty | ⟨_, _, hspec⟩
    · omega
    · dsimp only at hspec
      rcases hspec with ⟨first', rest', hp', hbr⟩
      have hheadEq : first' = first :=
        (List.cons.inj (hp'.symm.trans hpartList)).1
      rw [hheadEq] at hbr
      rcases hbr with ⟨_, hbrace⟩ | ⟨hnot, _⟩
      · exact hbrace
      · exact absurd hfirst hnot
  · intro hbrace
    unfold TemplatePartNoneSpec
    exact Or.inr ⟨hstartLt, hfinish, first, rest, hpartList,
      Or.inl ⟨hfirst, hbrace⟩⟩

private theorem templatePartNoneSpec_iff_literal
    (stem : Slice Std.U8) (start finish : Std.Usize)
    (hstartLt : start.val < finish.val)
    (hfinish : finish.val ≤ stem.val.length)
    (first : Std.U8) (rest : List Std.U8)
    (hpartList : PartList stem start finish = first :: rest)
    (hfirst : first.val ≠ 123) :
    TemplatePartNoneSpec stem start finish ↔
      LiteralOutcome (PartList stem start finish) none := by
  constructor
  · intro hspec
    unfold TemplatePartNoneSpec at hspec
    rcases hspec with hEmpty | ⟨_, _, hspec⟩
    · omega
    · dsimp only at hspec
      rcases hspec with ⟨first', rest', hp', hbr⟩
      have hheadEq : first' = first :=
        (List.cons.inj (hp'.symm.trans hpartList)).1
      rw [hheadEq] at hbr
      rcases hbr with ⟨h123, _⟩ | ⟨_, hlit⟩
      · exact absurd h123 hfirst
      · exact hlit
  · intro hlit
    unfold TemplatePartNoneSpec
    exact Or.inr ⟨hstartLt, hfinish, first, rest, hpartList,
      Or.inr ⟨hfirst, hlit⟩⟩

theorem TemplatePartSomeSpec_not_NoneSpec
    (stem : Slice Std.U8) (start finish : Std.Usize)
    (f : request.GatewayField)
    (hs : TemplatePartSomeSpec stem start finish f)
    (hn : TemplatePartNoneSpec stem start finish) : False := by
  unfold TemplatePartSomeSpec at hs
  unfold TemplatePartNoneSpec at hn
  rcases hs with ⟨_, _, hs⟩
  dsimp only at hs
  rcases hs with ⟨firstS, restS, hpS, hbrS⟩
  rcases hn with hEmpty | ⟨_, _, hn⟩
  · omega
  · dsimp only at hn
    rcases hn with ⟨firstN, restN, hpN, hbrN⟩
    have hfirstEq : firstS = firstN :=
      (List.cons.inj (hpS.symm.trans hpN)).1
    have hbrN' : (firstS.val = 123 ∧ BraceNoneOutcome (PartList stem start finish)) ∨
        (firstS.val ≠ 123 ∧
          LiteralOutcome (PartList stem start finish) none) := by
      rw [← hfirstEq] at hbrN
      exact hbrN
    rcases hbrS with ⟨h123S, hbraceS⟩ | ⟨hneS, hlitS⟩
    · rcases hbrN' with ⟨_, hbraceN⟩ | ⟨hneN, _⟩
      · exact (braceSomeOutcome_not_braceNoneOutcome hbraceS) hbraceN
      · exact absurd h123S hneN
    · rcases hbrN' with ⟨h123N, _⟩ | ⟨_, hlitN⟩
      · exact absurd h123N hneS
      · have hEq := LiteralOutcome_unique hlitS hlitN
        cases hEq

theorem TemplatePartSomeSpec_unique
    (stem : Slice Std.U8) (start finish : Std.Usize)
    {f1 f2 : request.GatewayField}
    (h1 : TemplatePartSomeSpec stem start finish f1)
    (h2 : TemplatePartSomeSpec stem start finish f2) : f1 = f2 := by
  unfold TemplatePartSomeSpec at h1 h2
  rcases h1 with ⟨_, _, h1⟩
  rcases h2 with ⟨_, _, h2⟩
  dsimp only at h1 h2
  rcases h1 with ⟨first1, rest1, hp1, hbr1⟩
  rcases h2 with ⟨first2, rest2, hp2, hbr2⟩
  have hfirstEq : first1 = first2 :=
    (List.cons.inj (hp1.symm.trans hp2)).1
  have hbr2' : (first1.val = 123 ∧ BraceSomeOutcome (PartList stem start finish) f2) ∨
      (first1.val ≠ 123 ∧
        LiteralOutcome (PartList stem start finish) (some f2)) := by
    rw [← hfirstEq] at hbr2
    exact hbr2
  rcases hbr1 with ⟨h1231, hbrace1⟩ | ⟨hne1, hlit1⟩
  · rcases hbr2' with ⟨_, hbrace2⟩ | ⟨hne2, _⟩
    · exact braceSomeOutcome_unique hbrace1 hbrace2
    · exact absurd h1231 hne2
  · rcases hbr2' with ⟨h1232, _⟩ | ⟨_, hlit2⟩
    · exact absurd h1232 hne1
    · exact Option.some.inj (LiteralOutcome_unique hlit1 hlit2)

theorem parse_gateway_template_part_brace_iff
    (stem : Slice Std.U8) (start finish : Std.Usize)
    (hstartLt : start.val < finish.val)
    (hfinish : finish.val ≤ stem.val.length)
    (hcap : 2 * stem.val.length + 2 < UScalarTy.Usize.size)
    (first : Std.U8) (rest : List Std.U8)
    (hpartList : PartList stem start finish = first :: rest)
    (hfirst : first.val = 123)
    (o : Option request.GatewayField) :
    request.parse_gateway_template_part stem start finish = .ok o ↔
      BraceOptionOutcome (PartList stem start finish) o := by
  have hstart : start.val ≤ finish.val := Nat.le_of_lt hstartLt
  obtain ⟨left, tail, part, leftover, off, hsplit1, hsub, hoffVal,
    hsplit2, htailVal, hpartEq⟩ :=
    template_part_slice_exact stem start finish hstart hfinish
  have hneqStart : finish ≠ start := by
    intro h; have hv := congrArg UScalar.val h; omega
  have hpartCons : part.val = first :: rest := by
    rw [hpartEq, hpartList]
  have hpartListEq : part.val =
      (stem.val.drop start.val).take (finish.val - start.val) := by
    rw [hpartEq]
    rfl
  have hpos : 0 < part.val.length := by
    rw [hpartCons]
    simp
  have hidx0 : Slice.index_usize part (⟨0, by decide⟩ : Std.Usize) = .ok first := by
    have h := Slice.index_usize_of_lt part (⟨0, by decide⟩ : Std.Usize) hpos
    simpa [hpartCons] using h
  have hpartLeStem : part.val.length ≤ stem.val.length := by
    rw [hpartListEq, List.length_take, List.length_drop]
    omega
  rw [← hpartEq]
  unfold request.parse_gateway_template_part
  rw [ite_eq_right hneqStart]
  simp only [hsplit1, bind_ok, hsub, hsplit2]
  simp only [hidx0, bind_ok]
  simp only [AuthzProof.Primitives.uscalar_eq_iff, hfirst, ite_true]
  by_cases hlt2 : part.val.length < 2
  · simp only [AuthzProof.Primitives.uscalar_lt_iff, Slice.len, hlt2, ite_true]
    have hnone : BraceNoneOutcome part.val :=
      braceNoneOutcome_len_lt (p := part.val) (first := first)
        (head_eq_some_of_cons rest hpartCons) hfirst hlt2
    exact ok_none_iff_braceOutcome hnone
  · have hge2 : 2 ≤ part.val.length := by omega
    simp only [AuthzProof.Primitives.uscalar_lt_iff, Slice.len, hlt2, ite_false]
    let offLast : Std.Usize :=
      ⟨part.val.length - 1, by have := part.bound; omega⟩
    have hsubAny : ∀ (n1 n2 : Std.Usize), n1.val = part.val.length → n2.val = 1 →
        n1 - n2 = Result.ok offLast := by
      intro n1 n2 h1 h2
      have hle : n2.val ≤ n1.val := by omega
      have h := UScalar.sub_of_le n1 n2 hle
      rw [h]
      apply congrArg Result.ok
      apply uscalar_eq_of_val_eq
      change n1.val - n2.val = offLast.val
      rw [h1, h2]
    have hlastLt : offLast.val < part.val.length := by
      dsimp [offLast]; omega
    have hidxLast : Slice.index_usize part offLast =
        .ok part.val[offLast.val] :=
      Slice.index_usize_of_lt part offLast hlastLt
    have hlastSome : part.val.getLast? = some part.val[offLast.val] := by
      have h := getLast?_eq_some_last (xs := part.val) hpos
      simpa [offLast] using h
    simp only [hsubAny, bind_ok, hidxLast, bind_ok]
    by_cases hlast : part.val[offLast.val].val = 125
    · simp only [uscalar_bne_eq_true_iff, hlast]
      simp
      let innerLeft : Slice Std.U8 := ⟨part.val.take 1, by
        have hle : (part.val.take 1).length ≤ 1 := by
          rw [List.length_take]
          exact Nat.min_le_left _ _
        have h1 : 1 < UScalarTy.Usize.size := by decide
        exact Nat.lt_of_le_of_lt hle h1⟩
      let innerTail : Slice Std.U8 := ⟨part.val.drop 1, by
        have hle : (part.val.drop 1).length ≤ part.val.length := by
          rw [List.length_drop]; omega
        exact Nat.lt_of_le_of_lt hle part.bound⟩
      have hsplitInner1 : core.slice.Slice.split_at part
          (⟨1, by decide⟩ : Std.Usize) = .ok (innerLeft, innerTail) := by
        have hstartLe : (⟨1, by decide⟩ : Std.Usize).val ≤ part.val.length := by
          show 1 ≤ part.val.length; omega
        obtain ⟨l, r, hs, hl, hr⟩ := DottedPathFull.split_at_val_exact part
          (⟨1, by decide⟩ : Std.Usize) hstartLe
        have hlEq : l = innerLeft := by
          apply slice_eq_of_val_eq
          exact hl
        have hrEq : r = innerTail := by
          apply slice_eq_of_val_eq
          exact hr
        rw [← hlEq, ← hrEq]
        exact hs
      simp only [hsplitInner1, bind_ok]
      let offInner : Std.Usize :=
        ⟨part.val.length - 2, by have := part.bound; omega⟩
      have hsubInnerAny : ∀ (n1 n2 : Std.Usize),
          n1.val = part.val.length → n2.val = 2 → n1 - n2 = Result.ok offInner := by
        intro n1 n2 h1 h2
        have hle : n2.val ≤ n1.val := by omega
        have h := UScalar.sub_of_le n1 n2 hle
        rw [h]
        apply congrArg Result.ok
        apply uscalar_eq_of_val_eq
        change n1.val - n2.val = offInner.val
        rw [h1, h2]
      have hoffInnerLe : offInner.val ≤ innerTail.val.length := by
        dsimp [offInner, innerTail]
        rw [List.length_drop]
        omega
      obtain ⟨inside, insideRest, hsplitInner2, hinsideVal, _⟩ :=
        DottedPathFull.split_at_val_exact innerTail offInner hoffInnerLe
      simp only [hsubInnerAny, bind_ok, hsplitInner2, bind_ok]
      have hinsideEq : inside.val =
          (part.val.drop 1).take (part.val.length - 2) := by
        simpa [innerTail, offInner] using hinsideVal
      have hinsideBrace : BraceInside part.val = inside.val := by
        unfold BraceInside
        exact hinsideEq.symm
      obtain ⟨eq, hfindEq, hfirstAt, _⟩ :=
        FindByteExact.find_byte_eq_expected inside (⟨61, by decide⟩ : Std.U8)
      simp only [hfindEq, bind_ok]
      obtain ⟨fieldName, restSlice, hsplitField, hfieldVal, hrestVal⟩ :=
        DottedPathFull.split_at_val_exact inside eq hfirstAt.1
      simp only [hsplitField, bind_ok]
      obtain ⟨hsplitEq, _⟩ :=
        firstEqSplit_of_find_byte inside eq fieldName restSlice hfindEq hsplitField
      have hsplitComp : FirstEqSplit (BraceInside part.val)
          fieldName.val restSlice.val := by
        rw [hinsideBrace]
        exact hsplitEq
      have hinsideLePart : inside.val.length ≤ part.val.length := by
        rw [hinsideEq, List.length_take, List.length_drop]
        omega
      have hfieldLePart : fieldName.val.length ≤ part.val.length := by
        rw [hfieldVal, List.length_take]
        omega
      have hrestLePart : restSlice.val.length ≤ part.val.length := by
        rw [hrestVal, List.length_drop]
        omega
      have hsnakeCap : 2 * fieldName.val.length < UScalarTy.Usize.size := by
        have : fieldName.val.length ≤ stem.val.length :=
          Nat.le_trans hfieldLePart hpartLeStem
        omega
      have hsnakeEq : request.snake fieldName =
          .ok (SnakeOutcome.snakeExpected fieldName) :=
        SnakeOutcome.snake_eq_expected fieldName hsnakeCap
      simp only [hsnakeEq, bind_ok]
      generalize hname1Def : SnakeOutcome.snakeExpected fieldName = name1
      have hsnakeSpec : SnakeListSpec fieldName.val name1 := by
        rw [← hname1Def]
        exact snakeExpected_spec fieldName hsnakeCap
      have hdotCap : fieldName.val.length + 1 < UScalarTy.Usize.size := by
        have : fieldName.val.length ≤ stem.val.length :=
          Nat.le_trans hfieldLePart hpartLeStem
        omega
      have hdotEq : request.dotted_path fieldName =
          .ok (SemanticOutcomes.dottedPathExpected fieldName) :=
        SemanticOutcomes.dotted_path_eq_expected fieldName hdotCap
      simp only [hdotEq, bind_ok]
      by_cases hgood : DottedPathFull.GoodSegments
          (DottedPathFull.SplitDots fieldName.val) false
      · have hb : SemanticOutcomes.dottedPathExpected fieldName = true :=
          (dottedPathExpected_eq_true_iff fieldName).mpr hgood
        rw [ite_eq_left hb]
        have hnameEmpty := AuthzProof.textIsEmpty name1
        simp only [hnameEmpty, bind_ok]
        by_cases hemptyName : name1.val = []
        · have hdec : decide (name1.val = []) = true := decide_eq_true hemptyName
          rw [ite_eq_left hdec]
          have hnone : BraceNoneOutcome part.val :=
            braceNoneOutcome_valid (p := part.val) (first := first)
              (last := part.val[offLast.val])
              hge2 (head_eq_some_of_cons rest hpartCons) hfirst
              hlastSome hlast hsplitComp hsnakeSpec
              (Or.inr (Or.inl ⟨hgood, hemptyName⟩))
          exact ok_none_iff_braceOutcome hnone
        · have hdec : decide (name1.val = []) = false := decide_eq_false hemptyName
          rw [ite_eq_right (by rw [hdec]; decide)]
          obtain ⟨emptyRestFlag, hemptyRestEq⟩ :=
            (show ∃ b, core.slice.Slice.is_empty restSlice = Result.ok b from
              ⟨decide (restSlice.val = []),
                AuthzProof.Primitives.slice_is_empty_exact restSlice⟩)
          simp only [hemptyRestEq, bind_ok]
          by_cases hemptyRest : restSlice.val = []
          · have hrestDec : emptyRestFlag = true := by
              have h := hemptyRestEq
              rw [AuthzProof.Primitives.slice_is_empty_exact] at h
              rw [decide_eq_true hemptyRest] at h
              exact (Result.ok.inj h).symm
            rw [ite_eq_left hrestDec]
            let path : alloc.vec.Vec request.GatewaySegment :=
              ⟨[request.GatewaySegment.Single], by
                show 1 < UScalarTy.Usize.size
                decide⟩
            have hpush : (alloc.vec.Vec.new request.GatewaySegment).push
                request.GatewaySegment.Single = Result.ok path :=
              alloc.vec.Vec.push_eq_ok_iff.mpr rfl
            simp only [hpush, bind_ok]
            let field : request.GatewayField :=
              { «name» := name1, path := path }
            have hsome : BraceSomeOutcome part.val field :=
              braceSomeOutcome_single (p := part.val) (first := first)
                (last := part.val[offLast.val])
                hge2 (head_eq_some_of_cons rest hpartCons) hfirst
                hlastSome hlast hsplitComp hsnakeSpec hgood hemptyName
                hemptyRest rfl (by simp [field, path])
            have hiff := ok_some_iff_braceOutcome hsome o
            simpa [field] using hiff
          · have hrestDec : emptyRestFlag = false := by
              have h := hemptyRestEq
              rw [AuthzProof.Primitives.slice_is_empty_exact] at h
              rw [decide_eq_false hemptyRest] at h
              exact (Result.ok.inj h).symm
            rw [ite_eq_right (by rw [hrestDec]; decide)]
            have hafterShape : restSlice.val = [] ∨
                ∃ tail, restSlice.val =
                  (⟨61, by decide⟩ : Std.U8) :: tail :=
              firstEqSplit_after_shape hsplitComp
            obtain ⟨tailPath, hrestCons⟩ : ∃ tail, restSlice.val =
                (⟨61, by decide⟩ : Std.U8) :: tail := by
              rcases hafterShape with hempty | hcons
              · exact absurd hempty hemptyRest
              · exact hcons
            obtain ⟨leftR, rawPath, hsplitRestEq, _, hrawVal⟩ :=
              (DottedPathFull.split_at_val_exact restSlice
                (⟨1, by decide⟩ : Std.Usize) (by
                  show 1 ≤ restSlice.val.length
                  rw [hrestCons]
                  simp))
            simp only [hsplitRestEq, bind_ok]
            have hrawTail : rawPath.val = tailPath := by
              rw [hrawVal, hrestCons]
              rfl
            have hrawLePart : rawPath.val.length ≤ part.val.length := by
              rw [hrawVal, List.length_drop]
              omega
            have hpathCap : rawPath.val.length + 1 < UScalarTy.Usize.size := by
              have : rawPath.val.length ≤ stem.val.length :=
                Nat.le_trans hrawLePart hpartLeStem
              omega
            obtain ⟨pathRes, hpathEq, hpathSpec⟩ :=
              PathExact.parse_gateway_path_total_and_exact rawPath hpathCap
            simp only [hpathEq, bind_ok]
            have hlistSliceEq : rawPath = listSlice tailPath := by
              apply slice_eq_of_val_eq
              have htailLe : tailPath.length ≤ stem.val.length := by
                rw [← hrawTail]
                exact Nat.le_trans hrawLePart hpartLeStem
              rw [hrawTail, listSlice_val (by omega)]
            have hpathSpecList : PathExact.GatewayPathSpec
                (listSlice tailPath) pathRes := by
              rw [← hlistSliceEq]
              exact hpathSpec
            cases pathRes with
            | none =>
              have hnone : BraceNoneOutcome part.val :=
                braceNoneOutcome_valid (p := part.val) (first := first)
                  (last := part.val[offLast.val])
                  hge2 (head_eq_some_of_cons rest hpartCons) hfirst
                  hlastSome hlast hsplitComp hsnakeSpec
                  (Or.inr (Or.inr ⟨hgood, hemptyName,
                    tailPath, hrestCons, hpathSpecList⟩))
              exact ok_none_iff_braceOutcome hnone
            | some value =>
              let field : request.GatewayField :=
                { «name» := name1, path := value }
              have hsome : BraceSomeOutcome part.val field :=
                braceSomeOutcome_path (p := part.val) (first := first)
                  (last := part.val[offLast.val]) (tail := tailPath)
                  (v := value)
                  hge2 (head_eq_some_of_cons rest hpartCons) hfirst
                  hlastSome hlast hsplitComp hsnakeSpec hgood hemptyName
                  hrestCons hpathSpecList rfl rfl
              have hiff := ok_some_iff_braceOutcome hsome o
              simpa [field] using hiff
      · have hbf : SemanticOutcomes.dottedPathExpected fieldName = false := by
          cases hb : SemanticOutcomes.dottedPathExpected fieldName with
          | false => rfl
          | true =>
            exact absurd ((dottedPathExpected_eq_true_iff fieldName).mp hb) hgood
        rw [ite_eq_right (by rw [hbf]; decide)]
        have hnone : BraceNoneOutcome part.val :=
          braceNoneOutcome_valid (p := part.val) (first := first)
            (last := part.val[offLast.val])
            hge2 (head_eq_some_of_cons rest hpartCons) hfirst
            hlastSome hlast hsplitComp hsnakeSpec (Or.inl hgood)
        exact ok_none_iff_braceOutcome hnone
    · have hlastne : part.val[offLast.val].val ≠ 125 := hlast
      have hnone : BraceNoneOutcome part.val :=
        braceNoneOutcome_last_ne (p := part.val) (first := first)
          (last := part.val[offLast.val])
          (head_eq_some_of_cons rest hpartCons) hfirst hge2
          hlastSome hlastne
      simp [AuthzProof.Primitives.uscalar_eq_iff, hlast]
      exact option_none_eq_iff_braceOutcome hnone

def TemplatePartOptionSpec (stem : Slice Std.U8) (start finish : Std.Usize)
    (o : Option request.GatewayField) : Prop :=
  match o with
  | none => TemplatePartNoneSpec stem start finish
  | some f => TemplatePartSomeSpec stem start finish f

/-- The generated parser's result on every in-bounds part: empty, literal
    and brace parts, accepted or refused. -/
theorem parse_gateway_template_part_iff
    (stem : Slice Std.U8) (start finish : Std.Usize)
    (hstart : start.val ≤ finish.val)
    (hfinish : finish.val ≤ stem.val.length)
    (hcap : 2 * stem.val.length + 2 < UScalarTy.Usize.size)
    (o : Option request.GatewayField) :
    request.parse_gateway_template_part stem start finish = .ok o ↔
      TemplatePartOptionSpec stem start finish o := by
  by_cases heq : finish.val = start.val
  · have hfs : finish = start := UScalar.val_inj heq
    rw [hfs, (parse_gateway_template_part_finish_eq_start_exact stem start).1]
    cases o with
    | none => exact ⟨fun _ => Or.inl rfl, fun _ => rfl⟩
    | some f =>
      constructor
      · intro h
        injection h with h
        cases h
      · intro h
        exact absurd h.1 (Nat.lt_irrefl _)
  · have hlt : start.val < finish.val := by omega
    cases hpart : PartList stem start finish with
    | nil =>
      have hlen := congrArg List.length hpart
      unfold PartList at hlen
      rw [List.length_take, List.length_drop, List.length_nil] at hlen
      omega
    | cons first rest =>
      by_cases hfirst : first.val = 123
      · rw [parse_gateway_template_part_brace_iff stem start finish hlt hfinish hcap
          first rest hpart hfirst]
        cases o with
        | none => exact (templatePartNoneSpec_iff_brace stem start finish hlt hfinish
            first rest hpart hfirst).symm
        | some f => exact (templatePartSomeSpec_iff_brace stem start finish hlt hfinish
            first rest hpart hfirst f).symm
      · rw [parse_gateway_template_part_literal_iff stem start finish o hlt hfinish hcap
          first rest hpart hfirst]
        cases o with
        | none => exact (templatePartNoneSpec_iff_literal stem start finish hlt hfinish
            first rest hpart hfirst).symm
        | some f => exact (templatePartSomeSpec_iff_literal stem start finish hlt hfinish
            first rest hpart hfirst f).symm

end AuthzProof.GatewayTemplateIff
