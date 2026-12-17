module
public import AuthzProof.Utf8
public import AuthzProof.Prefix
public import AuthzProof.Primitives

/-! Representation and totality laws for the generated catalog ETag encoder,
`descriptor.Catalog.etag`, and its generated helper functions.

The definitions in this file are specification-level byte relations only.
Every computation proved below is the generated Rust-derived function from
`Generated.lean`; no Lean implementation is substituted for it. Capacity
premises are explicit strict bounds below `UScalarTy.Usize.size`. -/

@[expose] public section
open Aeneas.Bounded authz
open Aeneas.Bounded.core.slice.iter
namespace AuthzProof.CatalogExtraLaws

/-- Wrap a byte value. On all values below 256 this is the ordinary byte. -/
def nbyte (n : Nat) : Std.U8 := ⟨n % 256, Nat.mod_lt n (by decide)⟩

@[simp] theorem nbyte_val (n : Nat) : (nbyte n).val = n % 256 := rfl

theorem nbyte_eq_of_lt {n : Nat} (h : n < 256) : nbyte n = ⟨n, h⟩ := by
  apply UScalar.val_inj
  simp [nbyte, Nat.mod_eq_of_lt h]

private theorem u8_of_val {b c : Std.U8} (h : b.val = c.val) : b = c :=
  UScalar.val_inj h

def tag (n : Nat) : List Std.U8 := [nbyte n]
def flag (b : Bool) (yes no : Nat) : List Std.U8 := [nbyte (if b then yes else no)]

def decLsd (fuel value : Nat) : List Nat :=
  match fuel with
  | 0 => []
  | fuel + 1 =>
      if value = 0 then [] else value % 10 :: decLsd fuel (value / 10)

def decNats (n : Nat) : List Nat :=
  if n = 0 then [0] else (decLsd 24 n).reverse

def decBytes (n : Nat) : List Std.U8 :=
  (decNats n).map (fun d => nbyte (48 + d))

def lenPrefixed (bytes : List Std.U8) : List Std.U8 :=
  decBytes bytes.length ++ tag 58 ++ bytes ++ tag 59

def classByte : descriptor.AccessClass → Std.U8
  | .Read => nbyte 114
  | .Create => nbyte 99
  | .Update => nbyte 117
  | .Delete => nbyte 100
  | .Admin => nbyte 97
  | .Execute => nbyte 120

def permissionSpec (p : descriptor.Permission) : List Std.U8 :=
  lenPrefixed p.key.val ++ lenPrefixed p.resource_type.val ++
    lenPrefixed p.operation.val ++ [classByte p.class] ++
    flag p.explicit_only 49 48

def atomSpec : domain.Atom → List Std.U8
  | .Literal text => tag 76 ++ lenPrefixed text.val
  | .Id text => tag 86 ++ lenPrefixed text.val

def patternSpec (p : domain.Pattern) : List Std.U8 :=
  decBytes p.atoms.val.length ++ tag 40 ++ p.atoms.val.flatMap atomSpec ++ tag 41

def patternsSpec (ps : Slice domain.Pattern) : List Std.U8 :=
  decBytes ps.val.length ++ tag 91 ++ ps.val.flatMap patternSpec ++ tag 93

def bindingTargetSpec : descriptor.Target → List Std.U8
  | .Root => tag 82
  | .Resource path => tag 88 ++ lenPrefixed path.val
  | .Parent path => tag 80 ++ lenPrefixed path.val
  | .ParentOf path => tag 81 ++ lenPrefixed path.val

def bindingSpec (b : descriptor.Binding) : List Std.U8 :=
  bindingTargetSpec b.target ++ patternsSpec b.patterns ++
    flag b.per_item 49 48 ++ decBytes b.wildcard_variables.val.length ++ tag 40 ++
    b.wildcard_variables.val.flatMap (fun t => lenPrefixed t.val) ++ tag 41

def dispositionSpec : descriptor.Disposition → List Std.U8
  | .Requirements => tag 81
  | .HandlerPolicy name => tag 72 ++ lenPrefixed name.val
  | .Unimplemented => tag 73
  | .Undeclared => tag 85

def itemFilterSpec : Option descriptor.Permission → List Std.U8
  | none => tag 45
  | some p => tag 70 ++ permissionSpec p

def requirementSpec (r : descriptor.Requirement) : List Std.U8 :=
  permissionSpec r.permission ++ bindingSpec r.binding ++
    match r.condition with
    | none => tag 45
    | some c => tag 67 ++ lenPrefixed c.val

def requirementsSpec (reqs : Slice descriptor.Requirement) : List Std.U8 :=
  decBytes reqs.val.length ++ tag 91 ++ reqs.val.flatMap requirementSpec ++ tag 93

def batchSpec : Option descriptor.Batch → List Std.U8
  | none => tag 45
  | some batch =>
      tag 66 ++ lenPrefixed batch.items.val ++
        (match batch.parent with
         | none => tag 45
         | some b => tag 80 ++ bindingSpec b) ++
        decBytes batch.hoisted.val.length ++ tag 40 ++
        batch.hoisted.val.flatMap (fun t => lenPrefixed t.val) ++ tag 41 ++
        (match batch.partial with
         | .Never => tag 78
         | .Always => tag 65
         | .RequestSelected => tag 81)

def standardByte : descriptor.Standard → Std.U8
  | .Get => nbyte 103
  | .List => nbyte 108
  | .Create => nbyte 99
  | .Update => nbyte 117
  | .Delete => nbyte 100
  | .BatchGet => nbyte 71
  | .BatchCreate => nbyte 67
  | .BatchUpdate => nbyte 85
  | .BatchDelete => nbyte 68

def addressSpec : Option descriptor.Address → List Std.U8
  | none => tag 45
  | some address =>
      tag 65 ++ [standardByte address.operation] ++
        lenPrefixed address.resource_type.val ++ bindingSpec address.binding

def writerFieldSpec (field : guards.Field) : List Std.U8 :=
  lenPrefixed field.path.val ++ flag field.message 109 115 ++
    flag field.collection 99 49 ++ flag field.map 109 49 ++
    flag field.output_only 111 119 ++
    (match field.oneof with
     | none => tag 48
     | some oneof => tag 49 ++ lenPrefixed oneof.val) ++
    (match field.guard with
     | none => tag 45
     | some guard => tag 103 ++ permissionSpec guard)

def writeByte : guards.Write → Std.U8
  | .Create => nbyte 67
  | .Update => nbyte 85
  | .Replace => nbyte 82

def writerSpec : Option guards.Writer → List Std.U8
  | none => tag 45
  | some writer =>
      [writeByte writer.operation] ++ flag writer.upsert_declared 49 48 ++
        lenPrefixed writer.body.val ++ bindingSpec writer.binding ++
        decBytes writer.fields.val.length ++ tag 123 ++
        writer.fields.val.flatMap writerFieldSpec ++ tag 125

def effectByte : descriptor.MethodEffect → Std.U8
  | .ReadOnly => nbyte 82
  | .Mutating => nbyte 87
  | .Destructive => nbyte 68
  | .Unknown => nbyte 85

def methodSpec (m : descriptor.Method) : List Std.U8 :=
  lenPrefixed m.rpc.val ++ lenPrefixed m.input.val ++
    dispositionSpec m.disposition ++ [effectByte m.effect] ++
    flag m.server_streaming 83 85 ++ requirementsSpec m.requirements ++
    itemFilterSpec m.item_filter ++ batchSpec m.batch ++
    addressSpec m.address ++ writerSpec m.writer

def methodsSpec (methods : Slice descriptor.Method) : List Std.U8 :=
  tag 77 ++ decBytes methods.val.length ++ tag 91 ++
    methods.val.flatMap methodSpec ++ tag 93

def keySpec (key : descriptor.Key) : List Std.U8 :=
  permissionSpec key.permission ++ patternsSpec key.patterns

def keysSpec (keys : Slice descriptor.Key) : List Std.U8 :=
  tag 75 ++ decBytes keys.val.length ++ tag 91 ++
    keys.val.flatMap keySpec ++ tag 93

def resourceSpec (resource : descriptor.Resource) : List Std.U8 :=
  lenPrefixed resource.resource_type.val ++ lenPrefixed resource.plural.val ++
    lenPrefixed resource.message.val ++ lenPrefixed resource.service.val ++
    lenPrefixed resource.noun.val ++ lenPrefixed resource.name_field.val ++
    patternsSpec resource.patterns

def resourcesSpec (resources : Slice descriptor.Resource) : List Std.U8 :=
  tag 82 ++ decBytes resources.val.length ++ tag 91 ++
    resources.val.flatMap resourceSpec ++ tag 93

def serviceSpec : Option name.Text → List Std.U8
  | none => tag 45
  | some service => tag 83 ++ lenPrefixed service.val

def canonicalSpec (c : descriptor.Catalog) : List Std.U8 :=
  tag 118 ++ tag 49 ++ serviceSpec c.service ++ resourcesSpec c.resources ++
    keysSpec c.keys ++ methodsSpec c.methods

def hexDigitNat (value : Nat) : Nat :=
  if value < 10 then 48 + value else 97 + (value - 10)

def escapeByteNat (value : Nat) : List Nat :=
  if 33 ≤ value ∧ value ≤ 126 ∧ value ≠ 34 ∧ value ≠ 37 then [value]
  else [37, hexDigitNat (value / 16), hexDigitNat (value % 16)]

def escapeBytes (bytes : List Std.U8) : List Std.U8 :=
  tag 34 ++ bytes.flatMap (fun b => (escapeByteNat b.val).map nbyte) ++ tag 34

def etagSpec (c : descriptor.Catalog) : List Std.U8 := escapeBytes (canonicalSpec c)

theorem push_exact (out : alloc.vec.Vec Std.U8) (b : Std.U8)
    (h : out.val.length + 1 < UScalarTy.Usize.size) :
    ∃ out', alloc.vec.Vec.push out b = .ok out' ∧ out'.val = out.val ++ [b] := by
  refine ⟨⟨out.val ++ [b], by simpa using h⟩, alloc.vec.Vec.push_of_lt out b h, rfl⟩

theorem extend_exact (out : alloc.vec.Vec Std.U8) (bytes : Slice Std.U8)
    (h : out.val.length + bytes.val.length < UScalarTy.Usize.size) :
    ∃ out', alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out bytes = .ok out' ∧
      out'.val = out.val ++ bytes.val := by
  refine ⟨⟨out.val ++ bytes.val, by simpa using h⟩,
    alloc.vec.Vec.extend_from_slice_of_identity (by intros; rfl) h rfl, rfl⟩

private theorem drop_head_eq {α : Type} {value : List α} {start : Std.Usize}
    {x : α} {rest : List α} (h : start.val < value.length)
    (hd : value.drop start.val = x :: rest) :
    value[start.val] = x ∧ value.drop (start.val + 1) = rest := by
  rw [List.drop_eq_getElem_cons h] at hd
  injection hd with hval htail
  exact ⟨hval, htail⟩

private theorem indexed_loop_exact {α : Type} (arr : Slice α)
    (body : alloc.vec.Vec Std.U8 × Std.Usize →
      Result (ControlFlow (alloc.vec.Vec Std.U8 × Std.Usize) (alloc.vec.Vec Std.U8)))
    (step : α → List Std.U8)
    (hdone : ∀ (out : alloc.vec.Vec Std.U8) (i : Std.Usize),
      i.val = arr.val.length → body (out, i) = .ok (.done out))
    (hstep : ∀ (x : α) (rest : List α) (i : Std.Usize) (out : alloc.vec.Vec Std.U8),
      i.val < arr.val.length → arr.val.drop i.val = x :: rest →
      out.val.length + (step x).length + 21 < UScalarTy.Usize.size →
      ∃ out' : alloc.vec.Vec Std.U8, ∃ j : Std.Usize,
        j.val = i.val + 1 ∧ body (out, i) = .ok (.cont (out', j)) ∧
        out'.val = out.val ++ step x)
    (rest : List α) (i : Std.Usize) (out : alloc.vec.Vec Std.U8)
    (hfit : i.val + rest.length = arr.val.length)
    (hdrop : arr.val.drop i.val = rest)
    (hroom : out.val.length + (rest.flatMap step).length + 21 <
      UScalarTy.Usize.size) :
    ∃ n out', n ≤ rest.length + 1 ∧
      Runs body (out, i) n (.ok out') ∧
      out'.val = out.val ++ rest.flatMap step := by
  induction rest generalizing i out with
  | nil =>
    have hi : i.val = arr.val.length := by simp at hfit; omega
    exact ⟨1, out, Nat.le_refl _, .done (hdone out i hi), by simp⟩
  | cons x tail ih =>
    have hi : i.val < arr.val.length := by simp only [List.length_cons] at hfit; omega
    obtain ⟨hx, htail⟩ := drop_head_eq hi hdrop
    have hroomStep : out.val.length + (step x).length + 21 < UScalarTy.Usize.size := by
      simp only [List.flatMap_cons, List.length_append] at hroom
      omega
    obtain ⟨out1, j, hj, hcont, hout1⟩ := hstep x tail i out hi hdrop hroomStep
    have hdropNext : arr.val.drop j.val = tail := by rw [hj, htail]
    have hfitNext : j.val + tail.length = arr.val.length := by
      simp only [List.length_cons] at hfit; omega
    have hroomTail : out1.val.length + (tail.flatMap step).length + 21 <
        UScalarTy.Usize.size := by
      rw [hout1, List.length_append]
      simp only [List.flatMap_cons, List.length_append] at hroom
      omega
    obtain ⟨n, out2, bound, run, hout2⟩ := ih j out1 hfitNext hdropNext hroomTail
    refine ⟨n + 1, out2, Nat.succ_le_succ bound, .cont hcont run, ?_⟩
    rw [hout2, hout1, List.flatMap_cons, List.append_assoc]

private theorem indexed_loop_exact_loop {α : Type} (arr : Slice α)
    (body : alloc.vec.Vec Std.U8 × Std.Usize →
      Result (ControlFlow (alloc.vec.Vec Std.U8 × Std.Usize) (alloc.vec.Vec Std.U8)))
    (step : α → List Std.U8)
    (hdone : ∀ (out : alloc.vec.Vec Std.U8) (i : Std.Usize),
      i.val = arr.val.length → body (out, i) = .ok (.done out))
    (hstep : ∀ (x : α) (rest : List α) (i : Std.Usize) (out : alloc.vec.Vec Std.U8),
      i.val < arr.val.length → arr.val.drop i.val = x :: rest →
      out.val.length + (step x).length + 21 < UScalarTy.Usize.size →
      ∃ out' : alloc.vec.Vec Std.U8, ∃ j : Std.Usize,
        j.val = i.val + 1 ∧ body (out, i) = .ok (.cont (out', j)) ∧
        out'.val = out.val ++ step x)
    (out : alloc.vec.Vec Std.U8)
    (hroom : out.val.length + (arr.val.flatMap step).length + 21 <
      UScalarTy.Usize.size) :
    ∃ out', loop body (out, (⟨0, by decide⟩ : Std.Usize)) = .ok out' ∧
      out'.val = out.val ++ arr.val.flatMap step := by
  obtain ⟨n, out', bound, run, hout⟩ :=
    indexed_loop_exact arr body step hdone hstep arr.val
      (⟨0, by decide⟩ : Std.Usize) out (by simp) (by simp) (by simpa using hroom)
  have steps : n ≤ LoopBound.steps (out, (⟨0, by decide⟩ : Std.Usize)) := by
    change n ≤ UScalarTy.Usize.size - 0
    rw [Nat.sub_zero]
    have := arr.bound
    omega
  exact ⟨out', run.iterate_eq steps, hout⟩

private theorem decLsd_zero (fuel : Nat) : decLsd fuel 0 = [] := by
  cases fuel <;> simp [decLsd]

private theorem decLsd_succ_of_ne_zero (fuel value : Nat) (h : value ≠ 0) :
    decLsd (fuel + 1) value =
      value % 10 :: decLsd fuel (value / 10) := by
  simp [decLsd, h]

private theorem decLsd_length_le (fuel value : Nat) :
    (decLsd fuel value).length ≤ fuel := by
  induction fuel generalizing value with
  | zero => simp [decLsd]
  | succ fuel ih =>
    by_cases h : value = 0
    · simp [decLsd, h]
    · simp only [decLsd_succ_of_ne_zero fuel value h, List.length_cons]
      exact Nat.succ_le_succ (ih (value / 10))

private theorem decLsd_eq_of_div_pow_eq_zero (f k value : Nat)
    (h : value / 10 ^ f = 0) :
    decLsd (f + k) value = decLsd f value := by
  induction f generalizing value with
  | zero =>
    simp only [Nat.pow_zero, Nat.div_one] at h
    subst value
    simp [decLsd_zero]
  | succ f ih =>
    by_cases hv : value = 0
    · simp [decLsd_zero, hv]
    · rw [show f + 1 + k = (f + k) + 1 by omega]
      rw [decLsd_succ_of_ne_zero (f + k) value hv,
        decLsd_succ_of_ne_zero f value hv]
      congr 1
      apply ih
      rw [Nat.pow_succ] at h
      have hdiv : value / 10 / 10 ^ f = value / (10 * 10 ^ f) := by
        rw [Nat.div_div_eq_div_mul]
      have h' : value / (10 * 10 ^ f) = 0 := by
        rw [Nat.mul_comm]
        exact h
      exact hdiv.trans h'

private theorem two_pow_sixty_four : (2 : Nat) ^ 64 = 18446744073709551616 := by
  decide

private theorem uscalar_lt_ten_pow_twenty (value : Std.Usize) : value.val < 10 ^ 20 := by
  have h := value.bound
  change value.val < UScalarTy.Usize.size at h
  have hsize : UScalarTy.Usize.size = 18446744073709551616 := rfl
  have hpow : (10 : Nat) ^ 20 = 100000000000000000000 := by decide
  omega

private theorem decLsd_24_length_le_twenty (value : Std.Usize) :
    (decLsd 24 value.val).length ≤ 20 := by
  have hlt : value.val < 10 ^ 20 := uscalar_lt_ten_pow_twenty value
  have hdiv : value.val / 10 ^ 20 = 0 := Nat.div_eq_of_lt hlt
  have heq : decLsd 24 value.val = decLsd 20 value.val := by
    have := decLsd_eq_of_div_pow_eq_zero 20 4 value.val hdiv
    simpa using this
  rw [heq]
  exact decLsd_length_le 20 value.val

private def digitByte (d : Nat) : Std.U8 := nbyte (48 + d)

private theorem digitByte_eq_lt {d : Nat} (h : d < 10) :
    digitByte d = ⟨48 + d, by rw [show UScalarTy.U8.size = 256 from rfl]; omega⟩ := by
  apply UScalar.val_inj
  have hlt : 48 + d < 256 := by omega
  simp [digitByte, nbyte, Nat.mod_eq_of_lt hlt]

private abbrev loop0State := Std.Usize × (alloc.vec.Vec Std.U8 × Std.Usize)
private abbrev loop0Body : loop0State → Result (ControlFlow loop0State (alloc.vec.Vec Std.U8)) :=
  fun state => descriptor.push_usize_dec_loop0.body state.1 state.2.1 state.2.2

private theorem loop0_unfold (value : Std.Usize) (digits : alloc.vec.Vec Std.U8)
    (steps : Std.Usize) :
    descriptor.push_usize_dec_loop0 value digits steps =
      loop loop0Body (value, (digits, steps)) := rfl

private theorem loop0_step (value : Std.Usize) (digits : alloc.vec.Vec Std.U8)
    (steps : Std.Usize) (hvalue : value.val ≠ 0) (hsteps : steps.val < 24)
    (hroom : digits.val.length + 1 < UScalarTy.Usize.size) :
    ∃ digits1 value1 steps1,
      loop0Body (value, (digits, steps)) =
        .ok (.cont (value1, (digits1, steps1))) ∧
      value1.val = value.val / 10 ∧ steps1.val = steps.val + 1 ∧
      digits1.val = digits.val ++ [nbyte (48 + value.val % 10)] := by
  let rem : Std.Usize :=
    ⟨value.val % 10, Nat.lt_of_le_of_lt (Nat.mod_le _ _) value.bound⟩
  have hrem : value % (⟨10, by decide⟩ : Std.Usize) = Result.ok rem :=
    UScalar.mod_of_ne_zero value (⟨10, by decide⟩ : Std.Usize) (by decide)
  let casted : Std.U8 := UScalar.cast .U8 rem
  have hcastval : casted.val = value.val % 10 := by
    rw [UScalar.cast_val]
    change rem.val % UScalarTy.U8.size = value.val % 10
    rw [show UScalarTy.U8.size = 256 from rfl]
    have hremlt : rem.val < 256 := by
      change value.val % 10 < 256
      have := Nat.mod_lt value.val (by decide : 0 < 10)
      omega
    exact Nat.mod_eq_of_lt hremlt
  have hmodlt : value.val % 10 < 10 := Nat.mod_lt _ (by decide)
  let b : Std.U8 := ⟨48 + value.val % 10, by
    rw [show UScalarTy.U8.size = 256 from rfl]; omega⟩
  have hadd : (⟨48, by decide⟩ : Std.U8) + casted = Result.ok b := by
    apply UScalar.add_eq_ok_iff.mpr
    change (48 + value.val % 10) = 48 + casted.val
    rw [hcastval]
  have hpush : alloc.vec.Vec.push digits b =
      .ok ⟨digits.val ++ [b], by simpa using hroom⟩ :=
    alloc.vec.Vec.push_of_lt digits b hroom
  let value1 : Std.Usize :=
    ⟨value.val / 10, Nat.lt_of_le_of_lt (Nat.div_le_self _ _) value.bound⟩
  have hdiv : value / (⟨10, by decide⟩ : Std.Usize) = Result.ok value1 :=
    UScalar.div_of_ne_zero value (⟨10, by decide⟩ : Std.Usize) (by decide)
  have hstepBound : steps.val + 1 < UScalarTy.Usize.size := by
    have hsize : UScalarTy.Usize.size = 18446744073709551616 := rfl
    have := steps.bound; omega
  let steps1 : Std.Usize := ⟨steps.val + 1, hstepBound⟩
  have hinc : steps + (⟨1, by decide⟩ : Std.Usize) = Result.ok steps1 :=
    UScalar.add_of_lt steps (⟨1, by decide⟩ : Std.Usize) hstepBound
  have hzeroFalse : ¬ (⟨24, by decide⟩ : Std.Usize) ≤ steps := by
    change ¬ 24 ≤ steps.val; omega
  have hzeroTrue : ¬ value ≤ (⟨0, by decide⟩ : Std.Usize) := by
    change ¬ value.val ≤ 0; omega
  have hbody : loop0Body (value, (digits, steps)) =
      .ok (.cont (value1, (⟨digits.val ++ [b], by simpa using hroom⟩, steps1))) := by
    simp only [loop0Body, descriptor.push_usize_dec_loop0.body]
    rw [ite_eq_left (show value > (⟨0, by decide⟩ : Std.Usize) from by
      change (0 : Nat) < value.val; omega)]
    rw [ite_eq_left (show steps < (⟨24, by decide⟩ : Std.Usize) from hsteps)]
    rw [hrem]
    simp only [bind_ok]
    have hcast : UScalar.cast .U8 rem = casted := rfl
    simp only [lift, bind_ok, hcast, hadd, hpush, hdiv, hinc]
  refine ⟨⟨digits.val ++ [b], by simpa using hroom⟩, value1, steps1, ?_, rfl, rfl, ?_⟩
  · simpa [hadd, hpush, hdiv, hinc] using hbody
  · have hb : b = nbyte (48 + value.val % 10) := by
      apply UScalar.val_inj
      change 48 + value.val % 10 = (48 + value.val % 10) % 256
      exact (Nat.mod_eq_of_lt (by omega : 48 + value.val % 10 < 256)).symm
    simp [hb]

private theorem loop0_runs_aux (fuel : Nat) :
    ∀ (value : Std.Usize) (digits : alloc.vec.Vec Std.U8) (steps : Std.Usize),
      steps.val + fuel = 24 →
      digits.val.length + (decLsd fuel value.val).length < UScalarTy.Usize.size →
      ∃ n out, n ≤ (decLsd fuel value.val).length + 1 ∧
        Runs loop0Body (value, (digits, steps)) n (.ok out) ∧
        out.val = digits.val ++ (decLsd fuel value.val).map digitByte := by
  intro value digits steps hsteps hroom
  induction fuel generalizing value digits steps with
  | zero =>
    have h24 : steps.val = 24 := by omega
    have hnotlt : ¬ steps < (⟨24, by decide⟩ : Std.Usize) := by
      change ¬ steps.val < 24; omega
    have hbody : loop0Body (value, (digits, steps)) =
        Result.ok (ControlFlow.done digits) := by
      by_cases hpos : value > (⟨0, by decide⟩ : Std.Usize)
      · simp only [loop0Body, descriptor.push_usize_dec_loop0.body]
        rw [ite_eq_left hpos, ite_eq_right hnotlt]
      · simp only [loop0Body, descriptor.push_usize_dec_loop0.body]
        rw [ite_eq_right hpos]
    refine ⟨1, digits, Nat.le_refl _, .done hbody, ?_⟩
    simp [decLsd]
  | succ fuel ih =>
    have hlt : steps.val < 24 := by omega
    by_cases hv : value.val = 0
    · have hnotgt : ¬ value > (⟨0, by decide⟩ : Std.Usize) := by
        change ¬ (0 : Nat) < value.val; omega
      have hbody : loop0Body (value, (digits, steps)) =
          Result.ok (ControlFlow.done digits) := by
        simp only [loop0Body, descriptor.push_usize_dec_loop0.body]
        rw [ite_eq_right hnotgt]
      have hdec : decLsd (fuel + 1) value.val = [] := by
        simp [decLsd, hv]
      refine ⟨1, digits, ?_, .done hbody, ?_⟩
      · rw [hdec]; simp
      · rw [hdec]; simp
    · have hdec : decLsd (fuel + 1) value.val =
          value.val % 10 :: decLsd fuel (value.val / 10) :=
        decLsd_succ_of_ne_zero fuel value.val hv
      have hroomOne : digits.val.length + 1 < UScalarTy.Usize.size := by
        rw [hdec, List.length_cons] at hroom; omega
      obtain ⟨digits1, value1, steps1, hbody, hval1, hsteps1, hdigits1⟩ :=
        loop0_step value digits steps hv hlt hroomOne
      have hfitNext : steps1.val + fuel = 24 := by omega
      have hroomNext : digits1.val.length + (decLsd fuel value1.val).length <
          UScalarTy.Usize.size := by
        rw [hdigits1, hval1]
        rw [hdec, List.length_cons] at hroom
        simp only [List.length_append, List.length_singleton] at hroom ⊢
        omega
      obtain ⟨n, out, bound, run, hout⟩ := ih value1 digits1 steps1 hfitNext hroomNext
      refine ⟨n + 1, out, ?_, .cont hbody run, ?_⟩
      · rw [hdec, List.length_cons, ← hval1]
        omega
      · rw [hout, hdigits1, hval1, hdec]
        simp only [List.map_cons, digitByte, List.append_assoc, List.singleton_append]

private theorem decBytes_pos_eq (value : Std.Usize) (hv : value.val ≠ 0) :
    decBytes value.val =
      (decLsd 24 value.val).reverse.map digitByte := by
  unfold decBytes decNats
  rw [ite_eq_right hv]
  rfl

private theorem loop0_exact (value : Std.Usize) (digits : alloc.vec.Vec Std.U8)
    (hroom : digits.val.length + (decLsd 24 value.val).length < UScalarTy.Usize.size)
    (hbudget : (decLsd 24 value.val).length + 1 ≤ UScalarTy.Usize.size - value.val) :
    ∃ out, descriptor.push_usize_dec_loop0 value digits (⟨0, by decide⟩ : Std.Usize) =
        .ok out ∧
      out.val = digits.val ++ (decLsd 24 value.val).map digitByte := by
  obtain ⟨n, out, bound, run, hout⟩ :=
    loop0_runs_aux 24 value digits (⟨0, by decide⟩ : Std.Usize) (by simp) (by simpa using hroom)
  have steps : n ≤ LoopBound.steps (value, (digits, (⟨0, by decide⟩ : Std.Usize))) := by
    change n ≤ UScalarTy.Usize.size - value.val
    omega
  have exec : descriptor.push_usize_dec_loop0 value digits (⟨0, by decide⟩ : Std.Usize) =
      .ok out := by
    rw [loop0_unfold]
    exact run.iterate_eq steps
  exact ⟨out, exec, hout⟩

private abbrev loop1Body (digits : alloc.vec.Vec Std.U8) :
    alloc.vec.Vec Std.U8 × Std.Usize →
      Result (ControlFlow (alloc.vec.Vec Std.U8 × Std.Usize) (alloc.vec.Vec Std.U8)) :=
  fun state => descriptor.push_usize_dec_loop1.body digits state.1 state.2

private theorem loop1_unfold (out digits : alloc.vec.Vec Std.U8) (i : Std.Usize) :
    descriptor.push_usize_dec_loop1 out digits i = loop (loop1Body digits) (out, i) := rfl

private theorem loop1_step (digits : alloc.vec.Vec Std.U8) (out : alloc.vec.Vec Std.U8)
    (i : Std.Usize) (hi : 0 < i.val) (hfit : i.val ≤ digits.val.length)
    (hroom : out.val.length + 1 < UScalarTy.Usize.size) :
    ∃ out1 i1, loop1Body digits (out, i) = .ok (.cont (out1, i1)) ∧
      i1.val = i.val - 1 ∧
      out1.val = out.val ++ [digits.val[i.val - 1]] := by
  have hpredBound : i.val - 1 < UScalarTy.Usize.size := by
    have := i.bound; omega
  let i1 : Std.Usize := ⟨i.val - 1, hpredBound⟩
  have hsub : i - (⟨1, by decide⟩ : Std.Usize) = Result.ok i1 :=
    UScalar.sub_of_le i (⟨1, by decide⟩ : Std.Usize) (by change 1 ≤ i.val; omega)
  have hi1lt : i1.val < digits.val.length := by
    change i.val - 1 < digits.val.length; omega
  have hidx : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U8) digits i1 =
      Result.ok digits.val[i1.val] := by
    apply Slice.index_usize_eq_ok_iff.mpr
    exact ⟨hi1lt, rfl⟩
  have hpush : alloc.vec.Vec.push out digits.val[i1.val] =
      Result.ok ⟨out.val ++ [digits.val[i1.val]], by simpa using hroom⟩ :=
    alloc.vec.Vec.push_of_lt out digits.val[i1.val] hroom
  have hgt : i > (⟨0, by decide⟩ : Std.Usize) := by
    change (0 : Nat) < i.val; exact hi
  have hbody : loop1Body digits (out, i) =
      Result.ok (.cont (⟨out.val ++ [digits.val[i1.val]], by simpa using hroom⟩, i1)) := by
    simp only [loop1Body, descriptor.push_usize_dec_loop1.body]
    rw [ite_eq_left hgt]
    simp only [bind_ok, hsub, hidx, hpush]
  refine ⟨⟨out.val ++ [digits.val[i1.val]], by simpa using hroom⟩, i1, ?_, rfl, rfl⟩
  simpa [hsub, hidx, hpush] using hbody

private theorem loop1_runs_aux (digits : alloc.vec.Vec Std.U8) (k : Nat) :
    ∀ (i : Std.Usize) (out : alloc.vec.Vec Std.U8),
      i.val = k → i.val ≤ digits.val.length →
      out.val.length + i.val < UScalarTy.Usize.size →
      ∃ n out', n ≤ i.val + 1 ∧
        Runs (loop1Body digits) (out, i) n (.ok out') ∧
        out'.val = out.val ++ (digits.val.take i.val).reverse := by
  induction k with
  | zero =>
    intro i out hk hi hroom
    have hnot : ¬ i > (⟨0, by decide⟩ : Std.Usize) := by
      change ¬ (0 : Nat) < i.val; omega
    have hbody : loop1Body digits (out, i) = Result.ok (ControlFlow.done out) := by
      simp only [loop1Body, descriptor.push_usize_dec_loop1.body]
      rw [ite_eq_right hnot]
    refine ⟨1, out, ?_, .done hbody, ?_⟩
    · rw [hk]; simp
    · rw [hk]; simp
  | succ k ih =>
    intro i out hk hi hroom
    have hpos : 0 < i.val := by omega
    have hroomOne : out.val.length + 1 < UScalarTy.Usize.size := by omega
    obtain ⟨out1, i1, hbody, hi1, hout1⟩ := loop1_step digits out i hpos hi hroomOne
    have hroomNext : out1.val.length + i1.val < UScalarTy.Usize.size := by
      rw [hout1, hi1]
      simp only [List.length_append, List.length_singleton]
      omega
    have hi1fit : i1.val ≤ digits.val.length := by omega
    have hk1 : i1.val = k := by omega
    obtain ⟨n, out2, bound, run, hout2⟩ := ih i1 out1 hk1 hi1fit hroomNext
    have hout2k : out2.val = out1.val ++ (digits.val.take k).reverse := by
      simpa only [hk1] using hout2
    have hout1k : out1.val = out.val ++ [digits.val[k]] := by
      have hidx : i.val - 1 = k := by omega
      simpa only [hidx] using hout1
    have htake : (digits.val.take i.val).reverse =
        digits.val[k] :: (digits.val.take k).reverse := by
      have hklt : k < digits.val.length := by omega
      rw [hk, List.take_succ_eq_append_getElem hklt]
      simp
    refine ⟨n + 1, out2, by omega, .cont hbody run, ?_⟩
    rw [hout2k, hout1k, htake]
    simp only [List.append_assoc, List.singleton_append]

private theorem loop1_exact (out digits : alloc.vec.Vec Std.U8) (i : Std.Usize)
    (hfit : i.val ≤ digits.val.length)
    (hroom : out.val.length + i.val < UScalarTy.Usize.size)
    (hbudget : i.val + 1 ≤ UScalarTy.Usize.size - i.val) :
    ∃ out', descriptor.push_usize_dec_loop1 out digits i = .ok out' ∧
      out'.val = out.val ++ (digits.val.take i.val).reverse := by
  obtain ⟨n, out', bound, run, hout⟩ :=
    loop1_runs_aux digits i.val i out rfl hfit hroom
  have steps : n ≤ LoopBound.steps (out, i) := by
    change n ≤ UScalarTy.Usize.size - i.val
    omega
  refine ⟨out', ?_, hout⟩
  rw [loop1_unfold]
  exact run.iterate_eq steps

theorem push_usize_dec_exact (out : alloc.vec.Vec Std.U8) (value : Std.Usize)
    (hbudget : value.val + 21 ≤ UScalarTy.Usize.size)
    (hroom : out.val.length + (decBytes value.val).length < UScalarTy.Usize.size) :
    ∃ out', descriptor.push_usize_dec out value = .ok out' ∧
      out'.val = out.val ++ decBytes value.val := by
  by_cases hv : value.val = 0
  · have hval0 : value = (⟨0, by decide⟩ : Std.Usize) :=
      UScalar.val_inj (by change value.val = 0; exact hv)
    have hdec0 : decBytes value.val = [nbyte 48] := by
      simp [decBytes, decNats, hv]
    have hroom1 : out.val.length + 1 < UScalarTy.Usize.size := by
      rw [hdec0, List.length_singleton] at hroom
      simpa using hroom
    let out1 : alloc.vec.Vec Std.U8 := ⟨out.val ++ [nbyte 48], by simpa using hroom1⟩
    have hpushLit : (⟨48, by decide⟩ : Std.U8) = nbyte 48 :=
      (nbyte_eq_of_lt (by decide : 48 < 256)).symm
    have hpush : alloc.vec.Vec.push out (⟨48, by decide⟩ : Std.U8) = Result.ok out1 := by
      rw [hpushLit]
      exact alloc.vec.Vec.push_of_lt out (nbyte 48) hroom1
    have hexec : descriptor.push_usize_dec out value = Result.ok out1 := by
      simp [descriptor.push_usize_dec, hval0, hpush]
    refine ⟨out1, hexec, ?_⟩
    rw [hdec0]
  · have hvalNot : value ≠ (⟨0, by decide⟩ : Std.Usize) := by
      intro h; exact hv (by rw [h])
    have hlen := decLsd_24_length_le_twenty value
    have hzeroBound : (decLsd 24 value.val).length + 1 ≤
        UScalarTy.Usize.size - value.val := by
      have hsize : UScalarTy.Usize.size = 18446744073709551616 := rfl
      omega
    have hzeroRoom : (alloc.vec.Vec.new Std.U8).val.length +
        (decLsd 24 value.val).length < UScalarTy.Usize.size := by
      have hsize : UScalarTy.Usize.size = 18446744073709551616 := rfl
      simp only [alloc.vec.Vec.new_val, List.length_nil, Nat.zero_add]
      omega
    obtain ⟨digits, hloop0, hdigits⟩ :=
      loop0_exact value (alloc.vec.Vec.new Std.U8) (by simpa using hzeroRoom) hzeroBound
    have hdigitsLen : digits.val.length = (decLsd 24 value.val).length := by
      rw [hdigits]
      simp
    let i : Std.Usize := alloc.vec.Vec.len digits
    have hiVal : i.val = digits.val.length := rfl
    have hfit : i.val ≤ digits.val.length := by rw [hiVal]; exact Nat.le_refl _
    have hroom1 : out.val.length + i.val < UScalarTy.Usize.size := by
      rw [hiVal, hdigitsLen]
      rw [decBytes_pos_eq value hv, List.length_map, List.length_reverse] at hroom
      exact hroom
    have hiLe20 : i.val ≤ 20 := by
      rw [hiVal, hdigitsLen]; exact hlen
    have hbudget1 : i.val + 1 ≤ UScalarTy.Usize.size - i.val := by
      have hsize : UScalarTy.Usize.size = 18446744073709551616 := rfl
      omega
    obtain ⟨out', hloop1, hout'⟩ :=
      loop1_exact out digits i hfit hroom1 hbudget1
    have hexec : descriptor.push_usize_dec out value = Result.ok out' := by
      simp only [descriptor.push_usize_dec, hvalNot]
      simp only [ite_false]
      rw [hloop0]
      simp only [bind_ok]
      simpa [i] using hloop1
    refine ⟨out', hexec, ?_⟩
    rw [hout']
    have htake : digits.val.take i.val = digits.val := by
      rw [hiVal, List.take_of_length_le (Nat.le_refl _)]
    rw [htake]
    have hdef : digits.val = (decLsd 24 value.val).map digitByte := by
      rw [hdigits]; simp
    rw [hdef, ← List.map_reverse, ← decBytes_pos_eq value hv]

theorem push_len_prefixed_exact (out : alloc.vec.Vec Std.U8) (bytes : Slice Std.U8)
    (hroom : out.val.length + (lenPrefixed bytes.val).length + 21 <
      UScalarTy.Usize.size) :
    ∃ out', descriptor.push_len_prefixed out bytes = .ok out' ∧
      out'.val = out.val ++ lenPrefixed bytes.val := by
  have hlenPref : (lenPrefixed bytes.val).length =
      (decBytes bytes.val.length).length + 1 + bytes.val.length + 1 := by
    simp [lenPrefixed, tag, List.length_append]
    omega
  have hdecRoom : out.val.length + (decBytes bytes.val.length).length <
      UScalarTy.Usize.size := by
    rw [hlenPref] at hroom; omega
  have hbudget : (Slice.len bytes).val + 21 ≤ UScalarTy.Usize.size := by
    show bytes.val.length + 21 ≤ UScalarTy.Usize.size
    have hle : bytes.val.length ≤ (lenPrefixed bytes.val).length := by
      rw [hlenPref]; omega
    omega
  obtain ⟨out1, hpushDec, hout1⟩ :=
    push_usize_dec_exact out (Slice.len bytes) (by simpa using hbudget) (by simpa using hdecRoom)
  have hout1' : out1.val = out.val ++ decBytes bytes.val.length := by
    simpa [Slice.len] using hout1
  have hout1len : out1.val.length = out.val.length + (decBytes bytes.val.length).length := by
    rw [hout1', List.length_append]
  have hroomColon : out1.val.length + 1 < UScalarTy.Usize.size := by
    rw [hout1len]; rw [hlenPref] at hroom; omega
  obtain ⟨out2, hpushColon, hout2⟩ :=
    push_exact out1 (⟨58, by decide⟩ : Std.U8) hroomColon
  have hout2len : out2.val.length =
      out.val.length + (decBytes bytes.val.length).length + 1 := by
    rw [hout2, List.length_append, List.length_singleton, hout1len]
  have hroomExt : out2.val.length + bytes.val.length < UScalarTy.Usize.size := by
    rw [hout2len]; rw [hlenPref] at hroom; omega
  obtain ⟨out3, hext, hout3⟩ := extend_exact out2 bytes hroomExt
  have hout3len : out3.val.length =
      out.val.length + (decBytes bytes.val.length).length + 1 + bytes.val.length := by
    rw [hout3, List.length_append, hout2len]
  have hroomSemi : out3.val.length + 1 < UScalarTy.Usize.size := by
    rw [hout3len]; rw [hlenPref] at hroom; omega
  obtain ⟨out4, hpushSemi, hout4⟩ :=
    push_exact out3 (⟨59, by decide⟩ : Std.U8) hroomSemi
  have hexec : descriptor.push_len_prefixed out bytes = Result.ok out4 := by
    simp only [descriptor.push_len_prefixed, bind_ok, hpushDec, hpushColon, hext, hpushSemi]
  refine ⟨out4, hexec, ?_⟩
  simp only [lenPrefixed, tag, hout4, hout3, hout2, hout1', List.append_assoc]
  rfl

theorem push_etag_class_exact (out : alloc.vec.Vec Std.U8) (cls : descriptor.AccessClass)
    (hroom : out.val.length + 1 + 21 < UScalarTy.Usize.size) :
    ∃ out', descriptor.push_etag_class out cls = .ok out' ∧
      out'.val = out.val ++ [classByte cls] := by
  have room : out.val.length + 1 < UScalarTy.Usize.size := by omega
  cases cls
  · obtain ⟨out', h, hval⟩ := push_exact out (⟨114, by decide⟩ : Std.U8) room
    exact ⟨out', by simpa [descriptor.push_etag_class] using h,
      by simpa [classByte, nbyte] using hval⟩
  · obtain ⟨out', h, hval⟩ := push_exact out (⟨99, by decide⟩ : Std.U8) room
    exact ⟨out', by simpa [descriptor.push_etag_class] using h,
      by simpa [classByte, nbyte] using hval⟩
  · obtain ⟨out', h, hval⟩ := push_exact out (⟨117, by decide⟩ : Std.U8) room
    exact ⟨out', by simpa [descriptor.push_etag_class] using h,
      by simpa [classByte, nbyte] using hval⟩
  · obtain ⟨out', h, hval⟩ := push_exact out (⟨100, by decide⟩ : Std.U8) room
    exact ⟨out', by simpa [descriptor.push_etag_class] using h,
      by simpa [classByte, nbyte] using hval⟩
  · obtain ⟨out', h, hval⟩ := push_exact out (⟨97, by decide⟩ : Std.U8) room
    exact ⟨out', by simpa [descriptor.push_etag_class] using h,
      by simpa [classByte, nbyte] using hval⟩
  · obtain ⟨out', h, hval⟩ := push_exact out (⟨120, by decide⟩ : Std.U8) room
    exact ⟨out', by simpa [descriptor.push_etag_class] using h,
      by simpa [classByte, nbyte] using hval⟩

theorem push_etag_disposition_exact (out : alloc.vec.Vec Std.U8)
    (disposition : descriptor.Disposition)
    (hroom : out.val.length + (dispositionSpec disposition).length + 21 <
      UScalarTy.Usize.size) :
    ∃ out', descriptor.push_etag_disposition out disposition = .ok out' ∧
      out'.val = out.val ++ dispositionSpec disposition := by
  cases disposition with
  | Requirements =>
    have hlen : (dispositionSpec .Requirements).length = 1 := rfl
    obtain ⟨out', h, hval⟩ := push_exact out (⟨81, by decide⟩ : Std.U8) (by rw [hlen] at hroom; omega)
    exact ⟨out', by simpa [descriptor.push_etag_disposition] using h,
      by simpa [dispositionSpec, tag, nbyte] using hval⟩
  | HandlerPolicy value =>
    have hlen : (dispositionSpec (.HandlerPolicy value)).length =
        1 + (lenPrefixed value.val).length := by
      simp [dispositionSpec, tag]
      omega
    have room1 : out.val.length + 1 < UScalarTy.Usize.size := by
      rw [hlen] at hroom; omega
    obtain ⟨out1, hpush, hout1⟩ := push_exact out (⟨72, by decide⟩ : Std.U8) room1
    have roomLen : out1.val.length + (lenPrefixed value.val).length + 21 <
        UScalarTy.Usize.size := by
      rw [hout1, List.length_append, List.length_singleton]
      rw [hlen] at hroom; omega
    have hab : name.Text.as_bytes value = Result.ok value := rfl
    obtain ⟨out2, hlenpref, hout2⟩ := push_len_prefixed_exact out1 value (by simpa using roomLen)
    have hexec : descriptor.push_etag_disposition out (.HandlerPolicy value) = Result.ok out2 := by
      simp only [descriptor.push_etag_disposition, hab, bind_ok, hpush, hlenpref]
    refine ⟨out2, hexec, ?_⟩
    simp only [dispositionSpec, tag, hout2, hout1, List.append_assoc]
    rfl
  | Unimplemented =>
    have hlen : (dispositionSpec .Unimplemented).length = 1 := rfl
    obtain ⟨out', h, hval⟩ := push_exact out (⟨73, by decide⟩ : Std.U8) (by rw [hlen] at hroom; omega)
    exact ⟨out', by simpa [descriptor.push_etag_disposition] using h,
      by simpa [dispositionSpec, tag, nbyte] using hval⟩
  | Undeclared =>
    have hlen : (dispositionSpec .Undeclared).length = 1 := rfl
    obtain ⟨out', h, hval⟩ := push_exact out (⟨85, by decide⟩ : Std.U8) (by rw [hlen] at hroom; omega)
    exact ⟨out', by simpa [descriptor.push_etag_disposition] using h,
      by simpa [dispositionSpec, tag, nbyte] using hval⟩

theorem decBytes_length_pos (n : Nat) : 1 ≤ (decBytes n).length := by
  unfold decBytes decNats
  by_cases h : n = 0
  · simp [h]
  · simp [h, decLsd]

theorem lenPrefixed_length_pos (bytes : List Std.U8) :
    1 ≤ (lenPrefixed bytes).length := by
  unfold lenPrefixed
  have h := decBytes_length_pos bytes.length
  simp only [List.length_append]
  omega

theorem flatMap_length_ge {α β : Type} (xs : List α) (f : α → List β)
    (hf : ∀ x, 1 ≤ (f x).length) : xs.length ≤ (xs.flatMap f).length := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.flatMap_cons, List.length_cons, List.length_append]
    have := hf x
    omega

theorem atomSpec_length_pos (a : domain.Atom) : 1 ≤ (atomSpec a).length := by
  cases a <;> simp [atomSpec, tag]

theorem push_etag_pattern_exact (out : alloc.vec.Vec Std.U8) (pattern : domain.Pattern)
    (hroom : out.val.length + (patternSpec pattern).length + 21 < UScalarTy.Usize.size) :
    ∃ out', descriptor.push_etag_pattern out pattern = .ok out' ∧
      out'.val = out.val ++ patternSpec pattern := by
  let atoms := pattern.atoms
  let n := atoms.val.length
  have hlenSpec : (patternSpec pattern).length =
      (decBytes n).length + 1 + (atoms.val.flatMap atomSpec).length + 1 := by
    simp [patternSpec, atoms, n, tag, List.length_append]
    omega
  have hdecRoom : out.val.length + (decBytes n).length < UScalarTy.Usize.size := by
    rw [hlenSpec] at hroom; omega
  have hcountLe : n ≤ (atoms.val.flatMap atomSpec).length := by
    have := flatMap_length_ge atoms.val atomSpec (fun a => atomSpec_length_pos a)
    simpa [n] using this
  have hbudget : (Slice.len atoms).val + 21 ≤ UScalarTy.Usize.size := by
    show n + 21 ≤ UScalarTy.Usize.size
    rw [hlenSpec] at hroom
    omega
  obtain ⟨out1, hpushDec, hout1⟩ :=
    push_usize_dec_exact out (Slice.len atoms) (by simpa using hbudget)
      (by simpa [atoms, n] using hdecRoom)
  have hout1' : out1.val = out.val ++ decBytes n := by
    simpa [Slice.len, atoms, n] using hout1
  have hout1len : out1.val.length = out.val.length + (decBytes n).length := by
    rw [hout1', List.length_append]
  have roomOpen : out1.val.length + 1 < UScalarTy.Usize.size := by
    rw [hout1len]; rw [hlenSpec] at hroom; omega
  obtain ⟨out2, hpushOpen, hout2⟩ :=
    push_exact out1 (⟨40, by decide⟩ : Std.U8) roomOpen
  have hout2' : out2.val = out.val ++ decBytes n ++ [nbyte 40] := by
    have : (⟨40, by decide⟩ : Std.U8) = nbyte 40 := (nbyte_eq_of_lt (by decide)).symm
    rw [hout2, hout1', this]
  have hout2len : out2.val.length = out.val.length + (decBytes n).length + 1 := by
    rw [hout2, List.length_append, List.length_singleton, hout1len]
  let loopBody := fun state : alloc.vec.Vec Std.U8 × Std.Usize =>
    descriptor.push_etag_pattern_loop.body atoms state.1 state.2
  have hdone : ∀ (out0 : alloc.vec.Vec Std.U8) (i : Std.Usize),
      i.val = atoms.val.length → loopBody (out0, i) = Result.ok (ControlFlow.done out0) := by
    intro out0 i hi
    have hnot : ¬ i < alloc.vec.Vec.len atoms := by
      change ¬ i.val < atoms.val.length; omega
    simp [loopBody, descriptor.push_etag_pattern_loop.body, hnot]
  have hstep : ∀ (x : domain.Atom) (rest : List domain.Atom) (i : Std.Usize)
      (out0 : alloc.vec.Vec Std.U8),
      i.val < atoms.val.length → atoms.val.drop i.val = x :: rest →
      out0.val.length + (atomSpec x).length + 21 < UScalarTy.Usize.size →
      ∃ out0' : alloc.vec.Vec Std.U8, ∃ j : Std.Usize,
        j.val = i.val + 1 ∧ loopBody (out0, i) = Result.ok (ControlFlow.cont (out0', j)) ∧
        out0'.val = out0.val ++ atomSpec x := by
    intro x rest i out0 hi hdrop hroomStep
    have hcond : i < alloc.vec.Vec.len atoms := hi
    have hhead := drop_head_eq hi hdrop
    have hidx : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice domain.Atom) atoms i =
        Result.ok x := by
      apply Slice.index_usize_eq_ok_iff.mpr
      exact ⟨hi, hhead.1⟩
    have hfitNext : i.val + 1 < UScalarTy.Usize.size := by
      have := atoms.bound; omega
    let j : Std.Usize := ⟨i.val + 1, hfitNext⟩
    have hnext : i + (⟨1, by decide⟩ : Std.Usize) = Result.ok j :=
      UScalar.add_of_lt i (⟨1, by decide⟩ : Std.Usize) hfitNext
    cases x with
    | Literal seg =>
      have roomTag : out0.val.length + 1 < UScalarTy.Usize.size := by
        have : (atomSpec (.Literal seg)).length = 1 + (lenPrefixed seg.val).length := by
          simp [atomSpec, tag] <;> omega
        omega
      obtain ⟨o1, htag, ho1⟩ := push_exact out0 (⟨76, by decide⟩ : Std.U8) roomTag
      have ho1len : o1.val.length = out0.val.length + 1 := by
        rw [ho1, List.length_append, List.length_singleton]
      have hab : name.Text.as_bytes seg = Result.ok seg := rfl
      have roomLP : o1.val.length + (lenPrefixed seg.val).length + 21 <
          UScalarTy.Usize.size := by
        have : (atomSpec (.Literal seg)).length = 1 + (lenPrefixed seg.val).length := by
          simp [atomSpec, tag] <;> omega
        omega
      obtain ⟨o2, hlp, ho2⟩ := push_len_prefixed_exact o1 seg (by simpa using roomLP)
      have hbody : loopBody (out0, i) =
          Result.ok (ControlFlow.cont (o2, j)) := by
        simp only [loopBody, descriptor.push_etag_pattern_loop.body, hcond, bind_ok, hidx,
          hab, htag, hlp, hnext]
        rfl
      refine ⟨o2, j, rfl, hbody, ?_⟩
      simp only [atomSpec, tag, ho2, ho1, List.append_assoc]
      rfl
    | Id var =>
      have roomTag : out0.val.length + 1 < UScalarTy.Usize.size := by
        have : (atomSpec (.Id var)).length = 1 + (lenPrefixed var.val).length := by
          simp [atomSpec, tag] <;> omega
        omega
      obtain ⟨o1, htag, ho1⟩ := push_exact out0 (⟨86, by decide⟩ : Std.U8) roomTag
      have ho1len : o1.val.length = out0.val.length + 1 := by
        rw [ho1, List.length_append, List.length_singleton]
      have hab : name.Text.as_bytes var = Result.ok var := rfl
      have roomLP : o1.val.length + (lenPrefixed var.val).length + 21 <
          UScalarTy.Usize.size := by
        have : (atomSpec (.Id var)).length = 1 + (lenPrefixed var.val).length := by
          simp [atomSpec, tag] <;> omega
        omega
      obtain ⟨o2, hlp, ho2⟩ := push_len_prefixed_exact o1 var (by simpa using roomLP)
      have hbody : loopBody (out0, i) =
          Result.ok (ControlFlow.cont (o2, j)) := by
        simp only [loopBody, descriptor.push_etag_pattern_loop.body, hcond, bind_ok, hidx,
          hab, htag, hlp, hnext]
        rfl
      refine ⟨o2, j, rfl, hbody, ?_⟩
      simp only [atomSpec, tag, ho2, ho1, List.append_assoc]
      rfl
  have roomLoop : out2.val.length + (atoms.val.flatMap atomSpec).length + 21 <
      UScalarTy.Usize.size := by
    rw [hout2len]
    rw [hlenSpec] at hroom
    omega
  obtain ⟨out3, hloop, hout3⟩ :=
    indexed_loop_exact_loop atoms loopBody atomSpec hdone hstep out2 (by simpa [loopBody] using roomLoop)
  have hroomClose : out3.val.length + 1 < UScalarTy.Usize.size := by
    rw [hout3, List.length_append, hout2len]
    rw [hlenSpec] at hroom
    omega
  obtain ⟨out4, hpushClose, hout4⟩ :=
    push_exact out3 (⟨41, by decide⟩ : Std.U8) hroomClose
  have hexec : descriptor.push_etag_pattern out pattern = Result.ok out4 := by
    have hpushDec' : descriptor.push_usize_dec out (alloc.vec.Vec.len pattern.atoms) =
        Result.ok out1 := by
      simpa [atoms, Slice.len, alloc.vec.Vec.len] using hpushDec
    have hloop' : descriptor.push_etag_pattern_loop out2 pattern.atoms
        (⟨0, by decide⟩ : Std.Usize) = Result.ok out3 := by
      change loop loopBody (out2, (⟨0, by decide⟩ : Std.Usize)) = Result.ok out3
      exact hloop
    simp only [descriptor.push_etag_pattern, bind_ok, hpushDec', hpushOpen, hloop', hpushClose]
  refine ⟨out4, hexec, ?_⟩
  have hcloseLit : (⟨41, by decide⟩ : Std.U8) = nbyte 41 :=
    (nbyte_eq_of_lt (by decide)).symm
  simp only [patternSpec, tag, hout4, hcloseLit, hout3, hout2', List.append_assoc]
  simp [atoms, n]

theorem patternSpec_length_pos (p : domain.Pattern) : 1 ≤ (patternSpec p).length := by
  unfold patternSpec
  have h := decBytes_length_pos p.atoms.val.length
  simp only [List.length_append]
  omega

theorem push_etag_patterns_exact (out : alloc.vec.Vec Std.U8) (patterns : Slice domain.Pattern)
    (hroom : out.val.length + (patternsSpec patterns).length + 21 <
      UScalarTy.Usize.size) :
    ∃ out', descriptor.push_etag_patterns out patterns = .ok out' ∧
      out'.val = out.val ++ patternsSpec patterns := by
  let n := patterns.val.length
  have hlenSpec : (patternsSpec patterns).length =
      (decBytes n).length + 1 + (patterns.val.flatMap patternSpec).length + 1 := by
    simp [patternsSpec, n, tag, List.length_append]
    omega
  have hdecRoom : out.val.length + (decBytes n).length < UScalarTy.Usize.size := by
    rw [hlenSpec] at hroom; omega
  have hcountLe : n ≤ (patterns.val.flatMap patternSpec).length := by
    have := flatMap_length_ge patterns.val patternSpec (fun p => patternSpec_length_pos p)
    simpa [n] using this
  have hbudget : (Slice.len patterns).val + 21 ≤ UScalarTy.Usize.size := by
    show n + 21 ≤ UScalarTy.Usize.size
    rw [hlenSpec] at hroom
    omega
  obtain ⟨out1, hpushDec, hout1⟩ :=
    push_usize_dec_exact out (Slice.len patterns) (by simpa using hbudget)
      (by simpa [n] using hdecRoom)
  have hout1' : out1.val = out.val ++ decBytes n := by
    simpa [Slice.len, n] using hout1
  have hout1len : out1.val.length = out.val.length + (decBytes n).length := by
    rw [hout1', List.length_append]
  have roomOpen : out1.val.length + 1 < UScalarTy.Usize.size := by
    rw [hout1len]; rw [hlenSpec] at hroom; omega
  obtain ⟨out2, hpushOpen, hout2⟩ :=
    push_exact out1 (⟨91, by decide⟩ : Std.U8) roomOpen
  have hout2' : out2.val = out.val ++ decBytes n ++ [nbyte 91] := by
    have : (⟨91, by decide⟩ : Std.U8) = nbyte 91 := (nbyte_eq_of_lt (by decide)).symm
    rw [hout2, hout1', this]
  have hout2len : out2.val.length = out.val.length + (decBytes n).length + 1 := by
    rw [hout2, List.length_append, List.length_singleton, hout1len]
  let loopBody := fun state : alloc.vec.Vec Std.U8 × Std.Usize =>
    descriptor.push_etag_patterns_loop.body patterns state.1 state.2
  have hdone : ∀ (out0 : alloc.vec.Vec Std.U8) (i : Std.Usize),
      i.val = patterns.val.length → loopBody (out0, i) = Result.ok (ControlFlow.done out0) := by
    intro out0 i hi
    have hnot : ¬ i < Slice.len patterns := by
      change ¬ i.val < patterns.val.length; omega
    simp [loopBody, descriptor.push_etag_patterns_loop.body, hnot]
  have hstep : ∀ (x : domain.Pattern) (rest : List domain.Pattern) (i : Std.Usize)
      (out0 : alloc.vec.Vec Std.U8),
      i.val < patterns.val.length → patterns.val.drop i.val = x :: rest →
      out0.val.length + (patternSpec x).length + 21 < UScalarTy.Usize.size →
      ∃ out0' : alloc.vec.Vec Std.U8, ∃ j : Std.Usize,
        j.val = i.val + 1 ∧ loopBody (out0, i) = Result.ok (ControlFlow.cont (out0', j)) ∧
        out0'.val = out0.val ++ patternSpec x := by
    intro x rest i out0 hi hdrop hroomStep
    have hcond : i < Slice.len patterns := hi
    have hhead := drop_head_eq hi hdrop
    have hidx : Slice.index_usize patterns i = Result.ok x := by
      apply Slice.index_usize_eq_ok_iff.mpr
      exact ⟨hi, hhead.1⟩
    have hfitNext : i.val + 1 < UScalarTy.Usize.size := by
      have := patterns.bound; omega
    let j : Std.Usize := ⟨i.val + 1, hfitNext⟩
    have hnext : i + (⟨1, by decide⟩ : Std.Usize) = Result.ok j :=
      UScalar.add_of_lt i (⟨1, by decide⟩ : Std.Usize) hfitNext
    obtain ⟨o1, hpattern, ho1⟩ := push_etag_pattern_exact out0 x hroomStep
    have hbody : loopBody (out0, i) = Result.ok (ControlFlow.cont (o1, j)) := by
      simp only [loopBody, descriptor.push_etag_patterns_loop.body, hcond, bind_ok, hidx,
        hpattern, hnext, ite_true]
    refine ⟨o1, j, rfl, hbody, ho1⟩
  have roomLoop : out2.val.length + (patterns.val.flatMap patternSpec).length + 21 <
      UScalarTy.Usize.size := by
    rw [hout2len]
    rw [hlenSpec] at hroom
    omega
  obtain ⟨out3, hloop, hout3⟩ :=
    indexed_loop_exact_loop patterns loopBody patternSpec hdone hstep out2
      (by simpa [loopBody] using roomLoop)
  have hroomClose : out3.val.length + 1 < UScalarTy.Usize.size := by
    rw [hout3, List.length_append, hout2len]
    rw [hlenSpec] at hroom
    omega
  obtain ⟨out4, hpushClose, hout4⟩ :=
    push_exact out3 (⟨93, by decide⟩ : Std.U8) hroomClose
  have hexec : descriptor.push_etag_patterns out patterns = Result.ok out4 := by
    have hpushDec' : descriptor.push_usize_dec out (Slice.len patterns) =
        Result.ok out1 := hpushDec
    have hloop' : descriptor.push_etag_patterns_loop out2 patterns
        (⟨0, by decide⟩ : Std.Usize) = Result.ok out3 := by
      change loop loopBody (out2, (⟨0, by decide⟩ : Std.Usize)) = Result.ok out3
      exact hloop
    simp only [descriptor.push_etag_patterns, bind_ok, hpushDec', hpushOpen, hloop', hpushClose]
  refine ⟨out4, hexec, ?_⟩
  have hcloseLit : (⟨93, by decide⟩ : Std.U8) = nbyte 93 :=
    (nbyte_eq_of_lt (by decide)).symm
  simp only [patternsSpec, tag, hout4, hcloseLit, hout3, hout2', List.append_assoc]
  simp [n]

theorem push_etag_permission_exact (out : alloc.vec.Vec Std.U8)
    (permission : descriptor.Permission)
    (hroom : out.val.length + (permissionSpec permission).length + 21 <
      UScalarTy.Usize.size) :
    ∃ out', descriptor.push_etag_permission out permission = .ok out' ∧
      out'.val = out.val ++ permissionSpec permission := by
  have hlen : (permissionSpec permission).length =
      (lenPrefixed permission.key.val).length +
      (lenPrefixed permission.resource_type.val).length +
      (lenPrefixed permission.operation.val).length + 1 + 1 := by
    simp [permissionSpec, flag, List.length_append]
    omega
  rw [hlen] at hroom
  have room1 : out.val.length + (lenPrefixed permission.key.val).length + 21 <
      UScalarTy.Usize.size := by omega
  have hab1 : name.Text.as_bytes permission.key = Result.ok permission.key := rfl
  obtain ⟨out1, hlen1, hout1⟩ := push_len_prefixed_exact out permission.key (by simpa using room1)
  have hout1len : out1.val.length =
      out.val.length + (lenPrefixed permission.key.val).length := by
    rw [hout1, List.length_append]
  have room2 : out1.val.length + (lenPrefixed permission.resource_type.val).length + 21 <
      UScalarTy.Usize.size := by rw [hout1len]; omega
  have hab2 : name.Text.as_bytes permission.resource_type = Result.ok permission.resource_type := rfl
  obtain ⟨out2, hlen2, hout2⟩ :=
    push_len_prefixed_exact out1 permission.resource_type (by simpa using room2)
  have hout2len : out2.val.length = out1.val.length +
      (lenPrefixed permission.resource_type.val).length := by
    rw [hout2, List.length_append]
  have room3 : out2.val.length + (lenPrefixed permission.operation.val).length + 21 <
      UScalarTy.Usize.size := by rw [hout2len, hout1len]; omega
  have hab3 : name.Text.as_bytes permission.operation = Result.ok permission.operation := rfl
  obtain ⟨out3, hlen3, hout3⟩ :=
    push_len_prefixed_exact out2 permission.operation (by simpa using room3)
  have hout3len : out3.val.length = out2.val.length +
      (lenPrefixed permission.operation.val).length := by
    rw [hout3, List.length_append]
  have roomClass : out3.val.length + 1 + 21 < UScalarTy.Usize.size := by
    rw [hout3len, hout2len, hout1len]; omega
  obtain ⟨out4, hclass, hout4⟩ :=
    push_etag_class_exact out3 permission.class (by simpa using roomClass)
  have hout4len : out4.val.length = out3.val.length + 1 := by
    rw [hout4, List.length_append, List.length_singleton]
  have roomFlag : out4.val.length + 1 + 21 < UScalarTy.Usize.size := by
    rw [hout4len, hout3len, hout2len, hout1len]; omega
  by_cases hexp : permission.explicit_only
  · obtain ⟨out5, hflag, hout5⟩ :=
      push_exact out4 (⟨49, by decide⟩ : Std.U8) (by omega)
    have hexec : descriptor.push_etag_permission out permission = Result.ok out5 := by
      simp [descriptor.push_etag_permission, hab1, hlen1, hab2, hlen2,
        hab3, hlen3, hclass, hexp, hflag]
    refine ⟨out5, hexec, ?_⟩
    have hflagSpec : flag permission.explicit_only 49 48 = [nbyte 49] := by simp [flag, hexp]
    simp only [permissionSpec, hflagSpec, hout5, hout4, hout3, hout2, hout1,
      List.append_assoc]
    rfl
  · obtain ⟨out5, hflag, hout5⟩ :=
      push_exact out4 (⟨48, by decide⟩ : Std.U8) (by omega)
    have hexec : descriptor.push_etag_permission out permission = Result.ok out5 := by
      simp [descriptor.push_etag_permission, hab1, hlen1, hab2, hlen2,
        hab3, hlen3, hclass, hexp, hflag]
    refine ⟨out5, hexec, ?_⟩
    have hflagSpec : flag permission.explicit_only 49 48 = [nbyte 48] := by simp [flag, hexp]
    simp only [permissionSpec, hflagSpec, hout5, hout4, hout3, hout2, hout1,
      List.append_assoc]
    rfl

private def bindingTargetCode (out : alloc.vec.Vec Std.U8) (target : descriptor.Target) :
    Result (alloc.vec.Vec Std.U8) :=
  match target with
  | .Root => alloc.vec.Vec.push out (⟨82, by decide⟩ : Std.U8)
  | .Resource path => do
      let out2 ← alloc.vec.Vec.push out (⟨88, by decide⟩ : Std.U8)
      let s ← name.Text.as_bytes path
      descriptor.push_len_prefixed out2 s
  | .Parent path => do
      let out2 ← alloc.vec.Vec.push out (⟨80, by decide⟩ : Std.U8)
      let s ← name.Text.as_bytes path
      descriptor.push_len_prefixed out2 s
  | .ParentOf path => do
      let out2 ← alloc.vec.Vec.push out (⟨81, by decide⟩ : Std.U8)
      let s ← name.Text.as_bytes path
      descriptor.push_len_prefixed out2 s

private theorem binding_match_eq (out : alloc.vec.Vec Std.U8)
    (target : descriptor.Target) :
    (match target with
      | descriptor.Target.Root => alloc.vec.Vec.push out (⟨82, by decide⟩ : Std.U8)
      | descriptor.Target.Resource path => do
          let out2 ← alloc.vec.Vec.push out (⟨88, by decide⟩ : Std.U8)
          let s ← name.Text.as_bytes path
          descriptor.push_len_prefixed out2 s
      | descriptor.Target.Parent path => do
          let out2 ← alloc.vec.Vec.push out (⟨80, by decide⟩ : Std.U8)
          let s ← name.Text.as_bytes path
          descriptor.push_len_prefixed out2 s
      | descriptor.Target.ParentOf path => do
          let out2 ← alloc.vec.Vec.push out (⟨81, by decide⟩ : Std.U8)
          let s ← name.Text.as_bytes path
          descriptor.push_len_prefixed out2 s) =
    bindingTargetCode out target := by
  cases target <;> rfl

private theorem bindingTargetCode_exact (out : alloc.vec.Vec Std.U8)
    (target : descriptor.Target)
    (hroom : out.val.length + (bindingTargetSpec target).length + 21 <
      UScalarTy.Usize.size) :
    ∃ out1, bindingTargetCode out target = Result.ok out1 ∧
      out1.val = out.val ++ bindingTargetSpec target := by
  cases target with
  | Root =>
    have hlen : (bindingTargetSpec .Root).length = 1 := rfl
    obtain ⟨out1, h, hval⟩ := push_exact out (⟨82, by decide⟩ : Std.U8)
      (by rw [hlen] at hroom; omega)
    exact ⟨out1, by simpa [bindingTargetCode] using h, by simpa [bindingTargetSpec, tag, nbyte] using hval⟩
  | Resource path =>
    have hlen : (bindingTargetSpec (.Resource path)).length =
        1 + (lenPrefixed path.val).length := by
      simp [bindingTargetSpec, tag]; omega
    rw [hlen] at hroom
    obtain ⟨out1, hpush, hout1⟩ :=
      push_exact out (⟨88, by decide⟩ : Std.U8) (by omega)
    have hout1len : out1.val.length = out.val.length + 1 := by
      rw [hout1, List.length_append, List.length_singleton]
    have hab : name.Text.as_bytes path = Result.ok path := rfl
    obtain ⟨out2, hlp, hout2⟩ :=
      push_len_prefixed_exact out1 path (by rw [hout1len]; omega)
    refine ⟨out2, ?_, ?_⟩
    · simp only [bindingTargetCode, hab, hpush, hlp, bind_ok]
    · simp only [bindingTargetSpec, tag, hout2, hout1, List.append_assoc]
      rfl
  | Parent path =>
    have hlen : (bindingTargetSpec (.Parent path)).length =
        1 + (lenPrefixed path.val).length := by
      simp [bindingTargetSpec, tag]; omega
    rw [hlen] at hroom
    obtain ⟨out1, hpush, hout1⟩ :=
      push_exact out (⟨80, by decide⟩ : Std.U8) (by omega)
    have hout1len : out1.val.length = out.val.length + 1 := by
      rw [hout1, List.length_append, List.length_singleton]
    have hab : name.Text.as_bytes path = Result.ok path := rfl
    obtain ⟨out2, hlp, hout2⟩ :=
      push_len_prefixed_exact out1 path (by rw [hout1len]; omega)
    refine ⟨out2, ?_, ?_⟩
    · simp only [bindingTargetCode, hab, hpush, hlp, bind_ok]
    · simp only [bindingTargetSpec, tag, hout2, hout1, List.append_assoc]
      rfl
  | ParentOf path =>
    have hlen : (bindingTargetSpec (.ParentOf path)).length =
        1 + (lenPrefixed path.val).length := by
      simp [bindingTargetSpec, tag]; omega
    rw [hlen] at hroom
    obtain ⟨out1, hpush, hout1⟩ :=
      push_exact out (⟨81, by decide⟩ : Std.U8) (by omega)
    have hout1len : out1.val.length = out.val.length + 1 := by
      rw [hout1, List.length_append, List.length_singleton]
    have hab : name.Text.as_bytes path = Result.ok path := rfl
    obtain ⟨out2, hlp, hout2⟩ :=
      push_len_prefixed_exact out1 path (by rw [hout1len]; omega)
    refine ⟨out2, ?_, ?_⟩
    · simp only [bindingTargetCode, hab, hpush, hlp, bind_ok]
    · simp only [bindingTargetSpec, tag, hout2, hout1, List.append_assoc]
      rfl

private theorem binding_loop1_eq_loop0 :
    descriptor.push_etag_binding_loop1 = descriptor.push_etag_binding_loop0 := rfl

private theorem push_etag_binding_wildcards_exact (out : alloc.vec.Vec Std.U8)
    (v : alloc.vec.Vec name.Text)
    (hroom : out.val.length +
      (v.val.flatMap (fun t : name.Text => lenPrefixed t.val)).length + 21 <
      UScalarTy.Usize.size) :
    ∃ out', descriptor.push_etag_binding_loop0 out v (⟨0, by decide⟩ : Std.Usize) = .ok out' ∧
      out'.val = out.val ++ v.val.flatMap (fun t : name.Text => lenPrefixed t.val) := by
  let step : name.Text → List Std.U8 := fun t => lenPrefixed t.val
  let loopBody := fun state : alloc.vec.Vec Std.U8 × Std.Usize =>
    descriptor.push_etag_binding_loop0.body v state.1 state.2
  have hdone : ∀ (out0 : alloc.vec.Vec Std.U8) (i : Std.Usize),
      i.val = v.val.length → loopBody (out0, i) = Result.ok (ControlFlow.done out0) := by
    intro out0 i hi
    have hnot : ¬ i < alloc.vec.Vec.len v := by
      change ¬ i.val < v.val.length; omega
    simp [loopBody, descriptor.push_etag_binding_loop0.body, hnot]
  have hstep : ∀ (x : name.Text) (rest : List name.Text) (i : Std.Usize)
      (out0 : alloc.vec.Vec Std.U8),
      i.val < v.val.length → v.val.drop i.val = x :: rest →
      out0.val.length + (step x).length + 21 < UScalarTy.Usize.size →
      ∃ out0' : alloc.vec.Vec Std.U8, ∃ j : Std.Usize,
        j.val = i.val + 1 ∧ loopBody (out0, i) = Result.ok (ControlFlow.cont (out0', j)) ∧
        out0'.val = out0.val ++ step x := by
    intro x rest i out0 hi hdrop hroomStep
    have hcond : i < alloc.vec.Vec.len v := hi
    have hhead := drop_head_eq hi hdrop
    have hidx : alloc.vec.Vec.index
        (core.slice.index.SliceIndexUsizeSlice name.Text) v i = Result.ok x := by
      apply Slice.index_usize_eq_ok_iff.mpr
      exact ⟨hi, hhead.1⟩
    have hfitNext : i.val + 1 < UScalarTy.Usize.size := by
      have := v.bound; omega
    let j : Std.Usize := ⟨i.val + 1, hfitNext⟩
    have hnext : i + (⟨1, by decide⟩ : Std.Usize) = Result.ok j :=
      UScalar.add_of_lt i (⟨1, by decide⟩ : Std.Usize) hfitNext
    have hab : name.Text.as_bytes x = Result.ok x := rfl
    obtain ⟨o1, hlp, ho1⟩ := push_len_prefixed_exact out0 x (by simpa [step] using hroomStep)
    have hbody : loopBody (out0, i) = Result.ok (ControlFlow.cont (o1, j)) := by
      simp only [loopBody, descriptor.push_etag_binding_loop0.body, hcond, bind_ok, hidx,
        hab, hlp, hnext, ite_true]
    refine ⟨o1, j, rfl, hbody, ?_⟩
    simpa [step] using ho1
  obtain ⟨out', hloop, hout⟩ :=
    indexed_loop_exact_loop v loopBody step hdone hstep out (by simpa [loopBody, step] using hroom)
  refine ⟨out', ?_, hout⟩
  change loop loopBody (out, (⟨0, by decide⟩ : Std.Usize)) = Result.ok out'
  exact hloop


private def bindingTailCode (binding : descriptor.Binding)
    (out1 : alloc.vec.Vec Std.U8) : Result (alloc.vec.Vec Std.U8) := do
  let s := alloc.vec.Vec.deref binding.patterns
  let out2 ← descriptor.push_etag_patterns out1 s
  if binding.per_item
  then
    let out3 ← alloc.vec.Vec.push out2 (⟨49, by decide⟩ : Std.U8)
    let i := alloc.vec.Vec.len binding.wildcard_variables
    let out4 ← descriptor.push_usize_dec out3 i
    let out5 ← alloc.vec.Vec.push out4 (⟨40, by decide⟩ : Std.U8)
    let out6 ← descriptor.push_etag_binding_loop0 out5 binding.wildcard_variables
      (⟨0, by decide⟩ : Std.Usize)
    alloc.vec.Vec.push out6 (⟨41, by decide⟩ : Std.U8)
  else
    let out3 ← alloc.vec.Vec.push out2 (⟨48, by decide⟩ : Std.U8)
    let i := alloc.vec.Vec.len binding.wildcard_variables
    let out4 ← descriptor.push_usize_dec out3 i
    let out5 ← alloc.vec.Vec.push out4 (⟨40, by decide⟩ : Std.U8)
    let out6 ← descriptor.push_etag_binding_loop1 out5 binding.wildcard_variables
      (⟨0, by decide⟩ : Std.Usize)
    alloc.vec.Vec.push out6 (⟨41, by decide⟩ : Std.U8)

private theorem push_etag_binding_eq_bind (out : alloc.vec.Vec Std.U8)
    (binding : descriptor.Binding) :
    descriptor.push_etag_binding out binding =
      (bindingTargetCode out binding.target >>= fun out1 => bindingTailCode binding out1) := by
  cases ht : binding.target <;>
    simp [descriptor.push_etag_binding, bindingTargetCode, bindingTailCode, ht, bind_assoc]

theorem push_etag_binding_exact (out : alloc.vec.Vec Std.U8)
    (binding : descriptor.Binding)
    (hroom : out.val.length + (bindingSpec binding).length + 21 <
      UScalarTy.Usize.size) :
    ∃ out', descriptor.push_etag_binding out binding = .ok out' ∧
      out'.val = out.val ++ bindingSpec binding := by
  have hlenSpec : (bindingSpec binding).length =
      (bindingTargetSpec binding.target).length + (patternsSpec binding.patterns).length +
      1 + (decBytes binding.wildcard_variables.val.length).length +
      1 + (binding.wildcard_variables.val.flatMap
        (fun t : name.Text => lenPrefixed t.val)).length + 1 := by
    simp [bindingSpec, flag, tag, List.length_append]
    omega
  rw [hlenSpec] at hroom
  have roomTarget : out.val.length + (bindingTargetSpec binding.target).length + 21 <
      UScalarTy.Usize.size := by omega
  obtain ⟨out1, htarget, hout1⟩ := bindingTargetCode_exact out binding.target roomTarget
  have hout1len : out1.val.length =
      out.val.length + (bindingTargetSpec binding.target).length := by
    rw [hout1, List.length_append]
  have roomPatterns : out1.val.length + (patternsSpec binding.patterns).length + 21 <
      UScalarTy.Usize.size := by rw [hout1len]; omega
  obtain ⟨out2, hpatterns, hout2⟩ :=
    push_etag_patterns_exact out1 binding.patterns (by simpa using roomPatterns)
  have hout2len : out2.val.length =
      out1.val.length + (patternsSpec binding.patterns).length := by
    rw [hout2, List.length_append]
  have hcountLe : binding.wildcard_variables.val.length ≤
      (binding.wildcard_variables.val.flatMap
        (fun t : name.Text => lenPrefixed t.val)).length := by
    exact flatMap_length_ge binding.wildcard_variables.val
      (fun t : name.Text => lenPrefixed t.val)
      (fun t => lenPrefixed_length_pos t.val)
  by_cases hper : binding.per_item
  · have roomFlag : out2.val.length + 1 + 21 < UScalarTy.Usize.size := by
      rw [hout2len, hout1len]; omega
    obtain ⟨out3, hpushFlag, hout3⟩ :=
      push_exact out2 (⟨49, by decide⟩ : Std.U8) (by omega)
    have hout3len : out3.val.length = out2.val.length + 1 := by
      rw [hout3, List.length_append, List.length_singleton]
    have hdecRoom : out3.val.length +
        (decBytes binding.wildcard_variables.val.length).length <
        UScalarTy.Usize.size := by
      rw [hout3len, hout2len, hout1len]; omega
    have hbudget : (Slice.len binding.wildcard_variables).val + 21 ≤
        UScalarTy.Usize.size := by
      show binding.wildcard_variables.val.length + 21 ≤ UScalarTy.Usize.size
      omega
    obtain ⟨out4, hpushDec, hout4⟩ :=
      push_usize_dec_exact out3 (Slice.len binding.wildcard_variables)
        (by simpa using hbudget) (by simpa using hdecRoom)
    have hout4' : out4.val = out3.val ++ decBytes binding.wildcard_variables.val.length := by
      simpa [Slice.len] using hout4
    have hout4len : out4.val.length = out3.val.length +
        (decBytes binding.wildcard_variables.val.length).length := by
      rw [hout4', List.length_append]
    have roomOpen : out4.val.length + 1 < UScalarTy.Usize.size := by
      rw [hout4len, hout3len, hout2len, hout1len]; omega
    obtain ⟨out5, hpushOpen, hout5⟩ :=
      push_exact out4 (⟨40, by decide⟩ : Std.U8) roomOpen
    have hout5len : out5.val.length = out4.val.length + 1 := by
      rw [hout5, List.length_append, List.length_singleton]
    have roomLoop : out5.val.length +
        (binding.wildcard_variables.val.flatMap
          (fun t : name.Text => lenPrefixed t.val)).length + 21 <
        UScalarTy.Usize.size := by
      rw [hout5len, hout4len, hout3len, hout2len, hout1len]; omega
    obtain ⟨out6, hloop, hout6⟩ :=
      push_etag_binding_wildcards_exact out5 binding.wildcard_variables
        (by simpa using roomLoop)
    have hout6len : out6.val.length = out5.val.length +
        (binding.wildcard_variables.val.flatMap
          (fun t : name.Text => lenPrefixed t.val)).length := by
      rw [hout6, List.length_append]
    have roomClose : out6.val.length + 1 < UScalarTy.Usize.size := by
      rw [hout6len, hout5len, hout4len, hout3len, hout2len, hout1len]; omega
    obtain ⟨out7, hpushClose, hout7⟩ :=
      push_exact out6 (⟨41, by decide⟩ : Std.U8) roomClose
    have hpushDecV : descriptor.push_usize_dec out3
        (alloc.vec.Vec.len binding.wildcard_variables) = Result.ok out4 := by
      simpa [Slice.len, alloc.vec.Vec.len] using hpushDec
    have htail : bindingTailCode binding out1 = Result.ok out7 := by
      simp [bindingTailCode, alloc.vec.Vec.deref_eq, hpatterns, hper, hpushFlag,
        hpushDecV, hpushOpen, hloop, hpushClose]
    have hexec : descriptor.push_etag_binding out binding = Result.ok out7 := by
      rw [push_etag_binding_eq_bind, htarget, bind_ok]
      exact htail
    refine ⟨out7, hexec, ?_⟩
    have hflagSpec : flag binding.per_item 49 48 = [nbyte 49] := by simp [flag, hper]
    simp only [bindingSpec, hflagSpec, tag, hout7, hout6, hout5, hout4', hout3, hout2,
      hout1, List.append_assoc]
    rfl
  · have roomFlag : out2.val.length + 1 + 21 < UScalarTy.Usize.size := by
      rw [hout2len, hout1len]; omega
    obtain ⟨out3, hpushFlag, hout3⟩ :=
      push_exact out2 (⟨48, by decide⟩ : Std.U8) (by omega)
    have hout3len : out3.val.length = out2.val.length + 1 := by
      rw [hout3, List.length_append, List.length_singleton]
    have hdecRoom : out3.val.length +
        (decBytes binding.wildcard_variables.val.length).length <
        UScalarTy.Usize.size := by
      rw [hout3len, hout2len, hout1len]; omega
    have hbudget : (Slice.len binding.wildcard_variables).val + 21 ≤
        UScalarTy.Usize.size := by
      show binding.wildcard_variables.val.length + 21 ≤ UScalarTy.Usize.size
      omega
    obtain ⟨out4, hpushDec, hout4⟩ :=
      push_usize_dec_exact out3 (Slice.len binding.wildcard_variables)
        (by simpa using hbudget) (by simpa using hdecRoom)
    have hout4' : out4.val = out3.val ++ decBytes binding.wildcard_variables.val.length := by
      simpa [Slice.len] using hout4
    have hout4len : out4.val.length = out3.val.length +
        (decBytes binding.wildcard_variables.val.length).length := by
      rw [hout4', List.length_append]
    have roomOpen : out4.val.length + 1 < UScalarTy.Usize.size := by
      rw [hout4len, hout3len, hout2len, hout1len]; omega
    obtain ⟨out5, hpushOpen, hout5⟩ :=
      push_exact out4 (⟨40, by decide⟩ : Std.U8) roomOpen
    have hout5len : out5.val.length = out4.val.length + 1 := by
      rw [hout5, List.length_append, List.length_singleton]
    have roomLoop : out5.val.length +
        (binding.wildcard_variables.val.flatMap
          (fun t : name.Text => lenPrefixed t.val)).length + 21 <
        UScalarTy.Usize.size := by
      rw [hout5len, hout4len, hout3len, hout2len, hout1len]; omega
    obtain ⟨out6, hloop0, hout6⟩ :=
      push_etag_binding_wildcards_exact out5 binding.wildcard_variables
        (by simpa using roomLoop)
    have hloop1 : descriptor.push_etag_binding_loop1 out5 binding.wildcard_variables
        (⟨0, by decide⟩ : Std.Usize) = Result.ok out6 := by
      rw [binding_loop1_eq_loop0]
      exact hloop0
    have hout6len : out6.val.length = out5.val.length +
        (binding.wildcard_variables.val.flatMap
          (fun t : name.Text => lenPrefixed t.val)).length := by
      rw [hout6, List.length_append]
    have roomClose : out6.val.length + 1 < UScalarTy.Usize.size := by
      rw [hout6len, hout5len, hout4len, hout3len, hout2len, hout1len]; omega
    obtain ⟨out7, hpushClose, hout7⟩ :=
      push_exact out6 (⟨41, by decide⟩ : Std.U8) roomClose
    have hpushDecV : descriptor.push_usize_dec out3
        (alloc.vec.Vec.len binding.wildcard_variables) = Result.ok out4 := by
      simpa [Slice.len, alloc.vec.Vec.len] using hpushDec
    have htail : bindingTailCode binding out1 = Result.ok out7 := by
      simp [bindingTailCode, alloc.vec.Vec.deref_eq, hpatterns, hper, hpushFlag,
        hpushDecV, hpushOpen, hloop1, hpushClose]
    have hexec : descriptor.push_etag_binding out binding = Result.ok out7 := by
      rw [push_etag_binding_eq_bind, htarget, bind_ok]
      exact htail
    refine ⟨out7, hexec, ?_⟩
    have hflagSpec : flag binding.per_item 49 48 = [nbyte 48] := by simp [flag, hper]
    simp only [bindingSpec, hflagSpec, tag, hout7, hout6, hout5, hout4', hout3, hout2,
      hout1, List.append_assoc]
    rfl

theorem push_etag_item_filter_exact (out : alloc.vec.Vec Std.U8)
    (filter : Option descriptor.Permission)
    (hroom : out.val.length + (itemFilterSpec filter).length + 21 <
      UScalarTy.Usize.size) :
    ∃ out', descriptor.push_etag_item_filter out filter = .ok out' ∧
      out'.val = out.val ++ itemFilterSpec filter := by
  cases filter with
  | none =>
    have hlen : (itemFilterSpec none).length = 1 := rfl
    obtain ⟨out', h, hval⟩ := push_exact out (⟨45, by decide⟩ : Std.U8)
      (by rw [hlen] at hroom; omega)
    exact ⟨out', by simpa [descriptor.push_etag_item_filter] using h,
      by simpa [itemFilterSpec, tag, nbyte] using hval⟩
  | some permission =>
    have hlen : (itemFilterSpec (some permission)).length =
        1 + (permissionSpec permission).length := by
      simp [itemFilterSpec, tag]; omega
    rw [hlen] at hroom
    obtain ⟨out1, hpush, hout1⟩ :=
      push_exact out (⟨70, by decide⟩ : Std.U8) (by omega)
    have hout1len : out1.val.length = out.val.length + 1 := by
      rw [hout1, List.length_append, List.length_singleton]
    obtain ⟨out2, hperm, hout2⟩ :=
      push_etag_permission_exact out1 permission (by rw [hout1len]; omega)
    refine ⟨out2, ?_, ?_⟩
    · simp only [descriptor.push_etag_item_filter, bind_ok, hpush, hperm]
    · simp only [itemFilterSpec, tag, hout2, hout1, List.append_assoc]
      rfl

theorem permissionSpec_length_pos (p : descriptor.Permission) :
    1 ≤ (permissionSpec p).length := by
  unfold permissionSpec
  have h := lenPrefixed_length_pos p.key.val
  simp only [List.length_append, flag, List.length_singleton]
  omega

theorem requirementSpec_length_pos (r : descriptor.Requirement) :
    1 ≤ (requirementSpec r).length := by
  unfold requirementSpec
  have h := permissionSpec_length_pos r.permission
  simp only [List.length_append]
  omega

theorem push_etag_requirements_exact (out : alloc.vec.Vec Std.U8)
    (reqs : Slice descriptor.Requirement)
    (hroom : out.val.length + (requirementsSpec reqs).length + 21 <
      UScalarTy.Usize.size) :
    ∃ out', descriptor.push_etag_requirements out reqs = .ok out' ∧
      out'.val = out.val ++ requirementsSpec reqs := by
  let n := reqs.val.length
  have hlenSpec : (requirementsSpec reqs).length =
      (decBytes n).length + 1 + (reqs.val.flatMap requirementSpec).length + 1 := by
    simp [requirementsSpec, n, tag, List.length_append]
    omega
  have hdecRoom : out.val.length + (decBytes n).length < UScalarTy.Usize.size := by
    rw [hlenSpec] at hroom; omega
  have hcountLe : n ≤ (reqs.val.flatMap requirementSpec).length := by
    have := flatMap_length_ge reqs.val requirementSpec
      (fun r => requirementSpec_length_pos r)
    simpa [n] using this
  have hbudget : (Slice.len reqs).val + 21 ≤ UScalarTy.Usize.size := by
    show n + 21 ≤ UScalarTy.Usize.size
    rw [hlenSpec] at hroom
    omega
  obtain ⟨out1, hpushDec, hout1⟩ :=
    push_usize_dec_exact out (Slice.len reqs) (by simpa using hbudget)
      (by simpa [n] using hdecRoom)
  have hout1' : out1.val = out.val ++ decBytes n := by
    simpa [Slice.len, n] using hout1
  have hout1len : out1.val.length = out.val.length + (decBytes n).length := by
    rw [hout1', List.length_append]
  have roomOpen : out1.val.length + 1 < UScalarTy.Usize.size := by
    rw [hout1len]; rw [hlenSpec] at hroom; omega
  obtain ⟨out2, hpushOpen, hout2⟩ :=
    push_exact out1 (⟨91, by decide⟩ : Std.U8) roomOpen
  have hout2' : out2.val = out.val ++ decBytes n ++ [nbyte 91] := by
    have : (⟨91, by decide⟩ : Std.U8) = nbyte 91 := (nbyte_eq_of_lt (by decide)).symm
    rw [hout2, hout1', this]
  have hout2len : out2.val.length = out.val.length + (decBytes n).length + 1 := by
    rw [hout2, List.length_append, List.length_singleton, hout1len]
  let loopBody := fun state : alloc.vec.Vec Std.U8 × Std.Usize =>
    descriptor.push_etag_requirements_loop.body reqs state.1 state.2
  have hdone : ∀ (out0 : alloc.vec.Vec Std.U8) (i : Std.Usize),
      i.val = reqs.val.length → loopBody (out0, i) = Result.ok (ControlFlow.done out0) := by
    intro out0 i hi
    have hnot : ¬ i < Slice.len reqs := by
      change ¬ i.val < reqs.val.length; omega
    simp [loopBody, descriptor.push_etag_requirements_loop.body, hnot]
  have hstep : ∀ (x : descriptor.Requirement) (rest : List descriptor.Requirement)
      (i : Std.Usize) (out0 : alloc.vec.Vec Std.U8),
      i.val < reqs.val.length → reqs.val.drop i.val = x :: rest →
      out0.val.length + (requirementSpec x).length + 21 < UScalarTy.Usize.size →
      ∃ out0' : alloc.vec.Vec Std.U8, ∃ j : Std.Usize,
        j.val = i.val + 1 ∧ loopBody (out0, i) = Result.ok (ControlFlow.cont (out0', j)) ∧
        out0'.val = out0.val ++ requirementSpec x := by
    intro x rest i out0 hi hdrop hroomStep
    rcases x with ⟨perm, bnd, cond⟩
    have hcond : i < Slice.len reqs := hi
    have hhead := drop_head_eq hi hdrop
    have hidx : Slice.index_usize reqs i =
        Result.ok ⟨perm, bnd, cond⟩ := by
      apply Slice.index_usize_eq_ok_iff.mpr
      exact ⟨hi, hhead.1⟩
    have hfitNext : i.val + 1 < UScalarTy.Usize.size := by
      have := reqs.bound; omega
    let j : Std.Usize := ⟨i.val + 1, hfitNext⟩
    have hnext : i + (⟨1, by decide⟩ : Std.Usize) = Result.ok j :=
      UScalar.add_of_lt i (⟨1, by decide⟩ : Std.Usize) hfitNext
    have hlenReq : (requirementSpec ⟨perm, bnd, cond⟩).length =
        (permissionSpec perm).length + (bindingSpec bnd).length +
        (match cond with
         | none => 1
         | some c => 1 + (lenPrefixed c.val).length) := by
      cases cond <;> simp [requirementSpec, tag, List.length_append] <;> omega
    rw [hlenReq] at hroomStep
    have roomPerm : out0.val.length + (permissionSpec perm).length + 21 <
        UScalarTy.Usize.size := by omega
    obtain ⟨o1, hperm, ho1⟩ := push_etag_permission_exact out0 perm (by simpa using roomPerm)
    have ho1len : o1.val.length = out0.val.length + (permissionSpec perm).length := by
      rw [ho1, List.length_append]
    have roomBind : o1.val.length + (bindingSpec bnd).length + 21 <
        UScalarTy.Usize.size := by rw [ho1len]; omega
    obtain ⟨o2, hbind, ho2⟩ := push_etag_binding_exact o1 bnd (by simpa using roomBind)
    have ho2len : o2.val.length = o1.val.length + (bindingSpec bnd).length := by
      rw [ho2, List.length_append]
    cases cond with
    | none =>
      have hroomStepN : out0.val.length +
          ((permissionSpec perm).length + (bindingSpec bnd).length + 1) + 21 <
          UScalarTy.Usize.size := by
        simpa [requirementSpec, tag, List.length_append] using hroomStep
      have roomFlag : o2.val.length + 1 + 21 < UScalarTy.Usize.size := by
        rw [ho2len, ho1len]; omega
      obtain ⟨o3, hpushFlag, ho3⟩ :=
        push_exact o2 (⟨45, by decide⟩ : Std.U8) (by omega)
      have hbody : loopBody (out0, i) = Result.ok (ControlFlow.cont (o3, j)) := by
        simp only [loopBody, descriptor.push_etag_requirements_loop.body, hcond, bind_ok,
          hidx, hperm, hbind, hpushFlag, hnext, ite_true]
      refine ⟨o3, j, rfl, hbody, ?_⟩
      simp only [requirementSpec, tag, ho3, ho2, ho1, List.append_assoc]
      rfl
    | some condition =>
      have hroomStepS : out0.val.length +
          ((permissionSpec perm).length + (bindingSpec bnd).length + 1 +
            (lenPrefixed condition.val).length) + 21 < UScalarTy.Usize.size := by
        have h := hroomStep
        simp only [] at h
        omega
      have roomTag : o2.val.length + 1 + 21 < UScalarTy.Usize.size := by
        rw [ho2len, ho1len]; omega
      obtain ⟨o3, hpushTag, ho3⟩ :=
        push_exact o2 (⟨67, by decide⟩ : Std.U8) (by omega)
      have ho3len : o3.val.length = o2.val.length + 1 := by
        rw [ho3, List.length_append, List.length_singleton]
      have hab : name.Text.as_bytes condition = Result.ok condition := rfl
      have roomLP : o3.val.length + (lenPrefixed condition.val).length + 21 <
          UScalarTy.Usize.size := by
        rw [ho3len, ho2len, ho1len]; omega
      obtain ⟨o4, hlp, ho4⟩ := push_len_prefixed_exact o3 condition (by simpa using roomLP)
      have hbody : loopBody (out0, i) = Result.ok (ControlFlow.cont (o4, j)) := by
        simp only [loopBody, descriptor.push_etag_requirements_loop.body, hcond, bind_ok,
          hidx, hperm, hbind, hab, hpushTag, hlp, hnext, ite_true]
      refine ⟨o4, j, rfl, hbody, ?_⟩
      simp only [requirementSpec, tag, ho4, ho3, ho2, ho1, List.append_assoc]
      rfl
  have roomLoop : out2.val.length + (reqs.val.flatMap requirementSpec).length + 21 <
      UScalarTy.Usize.size := by
    rw [hout2len]
    rw [hlenSpec] at hroom
    omega
  obtain ⟨out3, hloop, hout3⟩ :=
    indexed_loop_exact_loop reqs loopBody requirementSpec hdone hstep out2
      (by simpa [loopBody] using roomLoop)
  have hroomClose : out3.val.length + 1 < UScalarTy.Usize.size := by
    rw [hout3, List.length_append, hout2len]
    rw [hlenSpec] at hroom
    omega
  obtain ⟨out4, hpushClose, hout4⟩ :=
    push_exact out3 (⟨93, by decide⟩ : Std.U8) hroomClose
  have hexec : descriptor.push_etag_requirements out reqs = Result.ok out4 := by
    have hloop' : descriptor.push_etag_requirements_loop out2 reqs
        (⟨0, by decide⟩ : Std.Usize) = Result.ok out3 := by
      change loop loopBody (out2, (⟨0, by decide⟩ : Std.Usize)) = Result.ok out3
      exact hloop
    simp only [descriptor.push_etag_requirements, bind_ok, hpushDec, hpushOpen, hloop',
      hpushClose]
  refine ⟨out4, hexec, ?_⟩
  have hcloseLit : (⟨93, by decide⟩ : Std.U8) = nbyte 93 :=
    (nbyte_eq_of_lt (by decide)).symm
  simp only [requirementsSpec, tag, hout4, hcloseLit, hout3, hout2', List.append_assoc]
  simp [n]

private theorem push_etag_batch_loop_exact (out : alloc.vec.Vec Std.U8)
    (v : alloc.vec.Vec name.Text)
    (hroom : out.val.length +
      (v.val.flatMap (fun t : name.Text => lenPrefixed t.val)).length + 21 <
      UScalarTy.Usize.size) :
    ∃ out', descriptor.push_etag_batch_loop out v (⟨0, by decide⟩ : Std.Usize) = .ok out' ∧
      out'.val = out.val ++ v.val.flatMap (fun t : name.Text => lenPrefixed t.val) := by
  let step : name.Text → List Std.U8 := fun t => lenPrefixed t.val
  let loopBody := fun state : alloc.vec.Vec Std.U8 × Std.Usize =>
    descriptor.push_etag_batch_loop.body v state.1 state.2
  have hdone : ∀ (out0 : alloc.vec.Vec Std.U8) (i : Std.Usize),
      i.val = v.val.length → loopBody (out0, i) = Result.ok (ControlFlow.done out0) := by
    intro out0 i hi
    have hnot : ¬ i < alloc.vec.Vec.len v := by
      change ¬ i.val < v.val.length; omega
    simp [loopBody, descriptor.push_etag_batch_loop.body, hnot]
  have hstep : ∀ (x : name.Text) (rest : List name.Text) (i : Std.Usize)
      (out0 : alloc.vec.Vec Std.U8),
      i.val < v.val.length → v.val.drop i.val = x :: rest →
      out0.val.length + (step x).length + 21 < UScalarTy.Usize.size →
      ∃ out0' : alloc.vec.Vec Std.U8, ∃ j : Std.Usize,
        j.val = i.val + 1 ∧ loopBody (out0, i) = Result.ok (ControlFlow.cont (out0', j)) ∧
        out0'.val = out0.val ++ step x := by
    intro x rest i out0 hi hdrop hroomStep
    have hcond : i < alloc.vec.Vec.len v := hi
    have hhead := drop_head_eq hi hdrop
    have hidx : alloc.vec.Vec.index
        (core.slice.index.SliceIndexUsizeSlice name.Text) v i = Result.ok x := by
      apply Slice.index_usize_eq_ok_iff.mpr
      exact ⟨hi, hhead.1⟩
    have hfitNext : i.val + 1 < UScalarTy.Usize.size := by
      have := v.bound; omega
    let j : Std.Usize := ⟨i.val + 1, hfitNext⟩
    have hnext : i + (⟨1, by decide⟩ : Std.Usize) = Result.ok j :=
      UScalar.add_of_lt i (⟨1, by decide⟩ : Std.Usize) hfitNext
    have hab : name.Text.as_bytes x = Result.ok x := rfl
    obtain ⟨o1, hlp, ho1⟩ := push_len_prefixed_exact out0 x (by simpa [step] using hroomStep)
    have hbody : loopBody (out0, i) = Result.ok (ControlFlow.cont (o1, j)) := by
      simp only [loopBody, descriptor.push_etag_batch_loop.body, hcond, bind_ok, hidx,
        hab, hlp, hnext, ite_true]
    refine ⟨o1, j, rfl, hbody, ?_⟩
    simpa [step] using ho1
  obtain ⟨out', hloop, hout⟩ :=
    indexed_loop_exact_loop v loopBody step hdone hstep out (by simpa [loopBody, step] using hroom)
  refine ⟨out', ?_, hout⟩
  change loop loopBody (out, (⟨0, by decide⟩ : Std.Usize)) = Result.ok out'
  exact hloop

private def batchParentSpec : Option descriptor.Binding → List Std.U8
  | none => tag 45
  | some binding => tag 80 ++ bindingSpec binding

private def batchParentCode (out : alloc.vec.Vec Std.U8) :
    Option descriptor.Binding → Result (alloc.vec.Vec Std.U8)
  | none => alloc.vec.Vec.push out (⟨45, by decide⟩ : Std.U8)
  | some binding => do
      let out1 ← alloc.vec.Vec.push out (⟨80, by decide⟩ : Std.U8)
      descriptor.push_etag_binding out1 binding

private theorem batchParentCode_exact (out : alloc.vec.Vec Std.U8)
    (parent : Option descriptor.Binding)
    (hroom : out.val.length + (batchParentSpec parent).length + 21 <
      UScalarTy.Usize.size) :
    ∃ out1, batchParentCode out parent = Result.ok out1 ∧
      out1.val = out.val ++ batchParentSpec parent := by
  cases parent with
  | none =>
    have hlen : (batchParentSpec none).length = 1 := rfl
    obtain ⟨out1, h, hval⟩ := push_exact out (⟨45, by decide⟩ : Std.U8)
      (by rw [hlen] at hroom; omega)
    exact ⟨out1, by simpa [batchParentCode] using h,
      by simpa [batchParentSpec, tag, nbyte] using hval⟩
  | some binding =>
    have hlen : (batchParentSpec (some binding)).length =
        1 + (bindingSpec binding).length := by
      simp [batchParentSpec, tag]; omega
    rw [hlen] at hroom
    obtain ⟨out1, hpush, hout1⟩ :=
      push_exact out (⟨80, by decide⟩ : Std.U8) (by omega)
    have hout1len : out1.val.length = out.val.length + 1 := by
      rw [hout1, List.length_append, List.length_singleton]
    obtain ⟨out2, hbind, hout2⟩ :=
      push_etag_binding_exact out1 binding (by rw [hout1len]; omega)
    refine ⟨out2, ?_, ?_⟩
    · simp only [batchParentCode, bind_ok, hpush, hbind]
    · simp only [batchParentSpec, tag, hout2, hout1, List.append_assoc]
      rfl

private def batchPartialByte : descriptor.PartialSuccess → Std.U8
  | .Never => nbyte 78
  | .Always => nbyte 65
  | .RequestSelected => nbyte 81

private def batchAfterParentCode (batch : descriptor.Batch)
    (out3 : alloc.vec.Vec Std.U8) : Result (alloc.vec.Vec Std.U8) := do
  let i := alloc.vec.Vec.len batch.hoisted
  let out4 ← descriptor.push_usize_dec out3 i
  let out5 ← alloc.vec.Vec.push out4 (⟨40, by decide⟩ : Std.U8)
  let out6 ← descriptor.push_etag_batch_loop out5 batch.hoisted (⟨0, by decide⟩ : Std.Usize)
  let out7 ← alloc.vec.Vec.push out6 (⟨41, by decide⟩ : Std.U8)
  match batch.partial with
  | .Never => alloc.vec.Vec.push out7 (⟨78, by decide⟩ : Std.U8)
  | .Always => alloc.vec.Vec.push out7 (⟨65, by decide⟩ : Std.U8)
  | .RequestSelected => alloc.vec.Vec.push out7 (⟨81, by decide⟩ : Std.U8)

private theorem push_etag_batch_none_exact (out : alloc.vec.Vec Std.U8)
    (hroom : out.val.length + (batchSpec none).length + 21 < UScalarTy.Usize.size) :
    ∃ out', descriptor.push_etag_batch out none = .ok out' ∧
      out'.val = out.val ++ batchSpec none := by
  have hlen : (batchSpec none).length = 1 := rfl
  obtain ⟨out', h, hval⟩ := push_exact out (⟨45, by decide⟩ : Std.U8)
    (by rw [hlen] at hroom; omega)
  exact ⟨out', by simpa [descriptor.push_etag_batch] using h,
    by simpa [batchSpec, tag, nbyte] using hval⟩

private theorem push_etag_batch_some_eq (out : alloc.vec.Vec Std.U8)
    (batch : descriptor.Batch) :
    descriptor.push_etag_batch out (some batch) =
      (do
        let out1 ← alloc.vec.Vec.push out (⟨66, by decide⟩ : Std.U8)
        let s ← name.Text.as_bytes batch.items
        let out2 ← descriptor.push_len_prefixed out1 s
        batchParentCode out2 batch.parent >>= fun out3 => batchAfterParentCode batch out3) := by
  cases hp : batch.parent <;>
    simp [descriptor.push_etag_batch, batchParentCode, batchAfterParentCode, hp, bind_assoc] <;>
    rfl

theorem push_etag_batch_exact (out : alloc.vec.Vec Std.U8) (batch : Option descriptor.Batch)
    (hroom : out.val.length + (batchSpec batch).length + 21 <
      UScalarTy.Usize.size) :
    ∃ out', descriptor.push_etag_batch out batch = .ok out' ∧
      out'.val = out.val ++ batchSpec batch := by
  cases batch with
  | none => exact push_etag_batch_none_exact out hroom
  | some batch1 =>
    have hlenSpec : (batchSpec (some batch1)).length =
        1 + (lenPrefixed batch1.items.val).length +
        (batchParentSpec batch1.parent).length +
        (decBytes batch1.hoisted.val.length).length + 1 +
        (batch1.hoisted.val.flatMap (fun t : name.Text => lenPrefixed t.val)).length +
        1 + 1 := by
      have hpartLen : (match batch1.partial with
          | descriptor.PartialSuccess.Never => [nbyte 78]
          | descriptor.PartialSuccess.Always => [nbyte 65]
          | descriptor.PartialSuccess.RequestSelected => [nbyte 81]).length = 1 := by
        cases batch1.partial <;> rfl
      simp only [batchSpec, batchParentSpec, tag, List.length_append,
        List.length_flatMap, List.length_singleton, hpartLen]
    rw [hlenSpec] at hroom
    have room66 : out.val.length + 1 + 21 < UScalarTy.Usize.size := by omega
    obtain ⟨out1, hpush66, hout1⟩ :=
      push_exact out (⟨66, by decide⟩ : Std.U8) (by omega)
    have hout1len : out1.val.length = out.val.length + 1 := by
      rw [hout1, List.length_append, List.length_singleton]
    have hab : name.Text.as_bytes batch1.items = Result.ok batch1.items := rfl
    have roomItems : out1.val.length + (lenPrefixed batch1.items.val).length + 21 <
        UScalarTy.Usize.size := by rw [hout1len]; omega
    obtain ⟨out2, hlenItems, hout2⟩ :=
      push_len_prefixed_exact out1 batch1.items (by simpa using roomItems)
    have hout2len : out2.val.length =
        out1.val.length + (lenPrefixed batch1.items.val).length := by
      rw [hout2, List.length_append]
    have roomParent : out2.val.length + (batchParentSpec batch1.parent).length + 21 <
        UScalarTy.Usize.size := by rw [hout2len, hout1len]; omega
    obtain ⟨out3, hparent, hout3⟩ :=
      batchParentCode_exact out2 batch1.parent (by simpa using roomParent)
    have hout3len : out3.val.length =
        out2.val.length + (batchParentSpec batch1.parent).length := by
      rw [hout3, List.length_append]
    have hcountLe : batch1.hoisted.val.length ≤
        (batch1.hoisted.val.flatMap (fun t : name.Text => lenPrefixed t.val)).length := by
      exact flatMap_length_ge batch1.hoisted.val
        (fun t : name.Text => lenPrefixed t.val)
        (fun t => lenPrefixed_length_pos t.val)
    have hdecRoom : out3.val.length +
        (decBytes batch1.hoisted.val.length).length < UScalarTy.Usize.size := by
      rw [hout3len, hout2len, hout1len]; omega
    have hbudget : (Slice.len batch1.hoisted).val + 21 ≤ UScalarTy.Usize.size := by
      show batch1.hoisted.val.length + 21 ≤ UScalarTy.Usize.size
      omega
    obtain ⟨out4, hpushDec, hout4⟩ :=
      push_usize_dec_exact out3 (Slice.len batch1.hoisted)
        (by simpa using hbudget) (by simpa using hdecRoom)
    have hout4' : out4.val = out3.val ++ decBytes batch1.hoisted.val.length := by
      simpa [Slice.len] using hout4
    have hout4len : out4.val.length =
        out3.val.length + (decBytes batch1.hoisted.val.length).length := by
      rw [hout4', List.length_append]
    have hpushDecV : descriptor.push_usize_dec out3
        (alloc.vec.Vec.len batch1.hoisted) = Result.ok out4 := by
      simpa [Slice.len, alloc.vec.Vec.len] using hpushDec
    have roomOpen : out4.val.length + 1 + 21 < UScalarTy.Usize.size := by
      rw [hout4len, hout3len, hout2len, hout1len]; omega
    obtain ⟨out5, hpushOpen, hout5⟩ :=
      push_exact out4 (⟨40, by decide⟩ : Std.U8) (by omega)
    have hout5len : out5.val.length = out4.val.length + 1 := by
      rw [hout5, List.length_append, List.length_singleton]
    have roomLoop : out5.val.length +
        (batch1.hoisted.val.flatMap (fun t : name.Text => lenPrefixed t.val)).length + 21 <
        UScalarTy.Usize.size := by
      rw [hout5len, hout4len, hout3len, hout2len, hout1len]; omega
    obtain ⟨out6, hloop, hout6⟩ :=
      push_etag_batch_loop_exact out5 batch1.hoisted (by simpa using roomLoop)
    have hout6len : out6.val.length = out5.val.length +
        (batch1.hoisted.val.flatMap (fun t : name.Text => lenPrefixed t.val)).length := by
      rw [hout6, List.length_append]
    have roomClose : out6.val.length + 1 + 21 < UScalarTy.Usize.size := by
      rw [hout6len, hout5len, hout4len, hout3len, hout2len, hout1len]; omega
    obtain ⟨out7, hpushClose, hout7⟩ :=
      push_exact out6 (⟨41, by decide⟩ : Std.U8) (by omega)
    have hout7len : out7.val.length = out6.val.length + 1 := by
      rw [hout7, List.length_append, List.length_singleton]
    have roomPartial : out7.val.length + 1 + 21 < UScalarTy.Usize.size := by
      rw [hout7len, hout6len, hout5len, hout4len, hout3len, hout2len, hout1len]; omega
    cases hpart : batch1.partial with
    | Never =>
      obtain ⟨out8, hpushPartial, hout8⟩ :=
        push_exact out7 (⟨78, by decide⟩ : Std.U8) (by omega)
      have htail : batchAfterParentCode batch1 out3 = Result.ok out8 := by
        simp [batchAfterParentCode, hpart, hpushDecV, hpushOpen, hloop, hpushClose,
          hpushPartial]
      have hpartialTail : (batchParentCode out2 batch1.parent >>= fun out3 =>
          batchAfterParentCode batch1 out3) = Result.ok out8 := by
        rw [hparent, bind_ok]; exact htail
      have hexec : descriptor.push_etag_batch out (some batch1) = Result.ok out8 := by
        rw [push_etag_batch_some_eq out batch1]
        simp only [hab, hpush66, hlenItems, bind_ok, hpartialTail]
      refine ⟨out8, hexec, ?_⟩
      simp only [batchSpec, batchParentSpec, tag, hpart, hout8, hout7, hout6, hout5,
        hout4', hout3, hout2, hout1, List.append_assoc]
      rfl
    | Always =>
      obtain ⟨out8, hpushPartial, hout8⟩ :=
        push_exact out7 (⟨65, by decide⟩ : Std.U8) (by omega)
      have htail : batchAfterParentCode batch1 out3 = Result.ok out8 := by
        simp [batchAfterParentCode, hpart, hpushDecV, hpushOpen, hloop, hpushClose,
          hpushPartial]
      have hpartialTail : (batchParentCode out2 batch1.parent >>= fun out3 =>
          batchAfterParentCode batch1 out3) = Result.ok out8 := by
        rw [hparent, bind_ok]; exact htail
      have hexec : descriptor.push_etag_batch out (some batch1) = Result.ok out8 := by
        rw [push_etag_batch_some_eq out batch1]
        simp only [hab, hpush66, hlenItems, bind_ok, hpartialTail]
      refine ⟨out8, hexec, ?_⟩
      simp only [batchSpec, batchParentSpec, tag, hpart, hout8, hout7, hout6, hout5,
        hout4', hout3, hout2, hout1, List.append_assoc]
      rfl
    | RequestSelected =>
      obtain ⟨out8, hpushPartial, hout8⟩ :=
        push_exact out7 (⟨81, by decide⟩ : Std.U8) (by omega)
      have htail : batchAfterParentCode batch1 out3 = Result.ok out8 := by
        simp [batchAfterParentCode, hpart, hpushDecV, hpushOpen, hloop, hpushClose,
          hpushPartial]
      have hpartialTail : (batchParentCode out2 batch1.parent >>= fun out3 =>
          batchAfterParentCode batch1 out3) = Result.ok out8 := by
        rw [hparent, bind_ok]; exact htail
      have hexec : descriptor.push_etag_batch out (some batch1) = Result.ok out8 := by
        rw [push_etag_batch_some_eq out batch1]
        simp only [hab, hpush66, hlenItems, bind_ok, hpartialTail]
      refine ⟨out8, hexec, ?_⟩
      simp only [batchSpec, batchParentSpec, tag, hpart, hout8, hout7, hout6, hout5,
        hout4', hout3, hout2, hout1, List.append_assoc]
      rfl

private theorem address_op_match_eq (out : alloc.vec.Vec Std.U8)
    (op : descriptor.Standard) :
    (match op with
      | descriptor.Standard.Get => alloc.vec.Vec.push out (⟨103, by decide⟩ : Std.U8)
      | descriptor.Standard.List => alloc.vec.Vec.push out (⟨108, by decide⟩ : Std.U8)
      | descriptor.Standard.Create => alloc.vec.Vec.push out (⟨99, by decide⟩ : Std.U8)
      | descriptor.Standard.Update => alloc.vec.Vec.push out (⟨117, by decide⟩ : Std.U8)
      | descriptor.Standard.Delete => alloc.vec.Vec.push out (⟨100, by decide⟩ : Std.U8)
      | descriptor.Standard.BatchGet => alloc.vec.Vec.push out (⟨71, by decide⟩ : Std.U8)
      | descriptor.Standard.BatchCreate => alloc.vec.Vec.push out (⟨67, by decide⟩ : Std.U8)
      | descriptor.Standard.BatchUpdate => alloc.vec.Vec.push out (⟨85, by decide⟩ : Std.U8)
      | descriptor.Standard.BatchDelete => alloc.vec.Vec.push out (⟨68, by decide⟩ : Std.U8)) =
    alloc.vec.Vec.push out (standardByte op) := by
  cases op <;> rfl

private def addressTailCode (address : descriptor.Address)
    (out2 : alloc.vec.Vec Std.U8) : Result (alloc.vec.Vec Std.U8) := do
  let s ← name.Text.as_bytes address.resource_type
  let out3 ← descriptor.push_len_prefixed out2 s
  descriptor.push_etag_binding out3 address.binding

private theorem push_etag_address_some_eq (out : alloc.vec.Vec Std.U8)
    (address : descriptor.Address) :
    descriptor.push_etag_address out (some address) =
      (do
        let out1 ← alloc.vec.Vec.push out (⟨65, by decide⟩ : Std.U8)
        let out2 ← alloc.vec.Vec.push out1 (standardByte address.operation)
        addressTailCode address out2) := by
  cases hop : address.operation <;>
    simp [descriptor.push_etag_address, addressTailCode, standardByte, nbyte, hop] <;>
    rfl

theorem push_etag_address_exact (out : alloc.vec.Vec Std.U8)
    (address : Option descriptor.Address)
    (hroom : out.val.length + (addressSpec address).length + 21 <
      UScalarTy.Usize.size) :
    ∃ out', descriptor.push_etag_address out address = .ok out' ∧
      out'.val = out.val ++ addressSpec address := by
  cases address with
  | none =>
    have hlen : (addressSpec none).length = 1 := rfl
    obtain ⟨out', h, hval⟩ := push_exact out (⟨45, by decide⟩ : Std.U8)
      (by rw [hlen] at hroom; omega)
    exact ⟨out', by simpa [descriptor.push_etag_address] using h,
      by simpa [addressSpec, tag, nbyte] using hval⟩
  | some address1 =>
    have hlen : (addressSpec (some address1)).length =
        1 + 1 + (lenPrefixed address1.resource_type.val).length +
        (bindingSpec address1.binding).length := by
      simp [addressSpec, tag, List.length_append]
      omega
    rw [hlen] at hroom
    obtain ⟨out1, hpush65, hout1⟩ :=
      push_exact out (⟨65, by decide⟩ : Std.U8) (by omega)
    have hout1len : out1.val.length = out.val.length + 1 := by
      rw [hout1, List.length_append, List.length_singleton]
    obtain ⟨out2, hpushOp, hout2⟩ :=
      push_exact out1 (standardByte address1.operation) (by omega)
    have hout2len : out2.val.length = out1.val.length + 1 := by
      rw [hout2, List.length_append, List.length_singleton]
    have hab : name.Text.as_bytes address1.resource_type = Result.ok address1.resource_type := rfl
    obtain ⟨out3, hlenpref, hout3⟩ :=
      push_len_prefixed_exact out2 address1.resource_type (by rw [hout2len, hout1len]; omega)
    have hout3len : out3.val.length =
        out2.val.length + (lenPrefixed address1.resource_type.val).length := by
      rw [hout3, List.length_append]
    obtain ⟨out4, hbind, hout4⟩ :=
      push_etag_binding_exact out3 address1.binding
        (by rw [hout3len, hout2len, hout1len]; omega)
    have htail : addressTailCode address1 out2 = Result.ok out4 := by
      simp [addressTailCode, hab, hlenpref, hbind]
    have hexec : descriptor.push_etag_address out (some address1) = Result.ok out4 := by
      rw [push_etag_address_some_eq out address1]
      simp only [hpush65, hpushOp, bind_ok, htail]
    refine ⟨out4, hexec, ?_⟩
    simp only [addressSpec, hout4, hout3, hout2, hout1, List.append_assoc]
    rfl

private theorem flag_length (cond : Bool) (yes no : Nat) :
    (flag cond yes no).length = 1 := by
  cases cond <;> rfl

private theorem if_push_flag_exact (out : alloc.vec.Vec Std.U8) (cond : Bool)
    (yes no : Nat) (hy : yes < 256) (hn : no < 256)
    (hroom : out.val.length + 1 + 21 < UScalarTy.Usize.size) :
    ∃ out',
      (if cond then alloc.vec.Vec.push out (⟨yes, hy⟩ : Std.U8)
       else alloc.vec.Vec.push out (⟨no, hn⟩ : Std.U8)) = .ok out' ∧
      out'.val = out.val ++ flag cond yes no := by
  have room : out.val.length + 1 < UScalarTy.Usize.size := by omega
  cases cond with
  | false =>
    obtain ⟨out', h, hval⟩ := push_exact out (⟨no, hn⟩ : Std.U8) room
    refine ⟨out', by simpa using h, ?_⟩
    rw [hval]
    simp only [flag, Bool.false_eq_true, ite_false]
    rw [← nbyte_eq_of_lt hn]
  | true =>
    obtain ⟨out', h, hval⟩ := push_exact out (⟨yes, hy⟩ : Std.U8) room
    refine ⟨out', by simpa using h, ?_⟩
    rw [hval]
    simp only [flag, ite_true]
    rw [← nbyte_eq_of_lt hy]

private def oneofSpec : Option name.Text → List Std.U8
  | none => tag 48
  | some oneof => tag 49 ++ lenPrefixed oneof.val

private def oneofCode (out : alloc.vec.Vec Std.U8) :
    Option name.Text → Result (alloc.vec.Vec Std.U8)
  | none => alloc.vec.Vec.push out (⟨48, by decide⟩ : Std.U8)
  | some oneof => do
      let out1 ← alloc.vec.Vec.push out (⟨49, by decide⟩ : Std.U8)
      let s ← name.Text.as_bytes oneof
      descriptor.push_len_prefixed out1 s

private theorem oneofCode_exact (out : alloc.vec.Vec Std.U8)
    (oneof : Option name.Text)
    (hroom : out.val.length + (oneofSpec oneof).length + 21 <
      UScalarTy.Usize.size) :
    ∃ out1, oneofCode out oneof = .ok out1 ∧
      out1.val = out.val ++ oneofSpec oneof := by
  cases oneof with
  | none =>
    have hlen : (oneofSpec none).length = 1 := rfl
    obtain ⟨out1, h, hval⟩ := push_exact out (⟨48, by decide⟩ : Std.U8)
      (by rw [hlen] at hroom; omega)
    exact ⟨out1, by simpa [oneofCode] using h,
      by simpa [oneofSpec, tag, nbyte] using hval⟩
  | some oneof1 =>
    have hlen : (oneofSpec (some oneof1)).length =
        1 + (lenPrefixed oneof1.val).length := by
      simp [oneofSpec, tag]; omega
    rw [hlen] at hroom
    obtain ⟨out1, hpush, hout1⟩ :=
      push_exact out (⟨49, by decide⟩ : Std.U8) (by omega)
    have hout1len : out1.val.length = out.val.length + 1 := by
      rw [hout1, List.length_append, List.length_singleton]
    have hab : name.Text.as_bytes oneof1 = Result.ok oneof1 := rfl
    obtain ⟨out2, hlp, hout2⟩ :=
      push_len_prefixed_exact out1 oneof1 (by rw [hout1len]; omega)
    refine ⟨out2, ?_, ?_⟩
    · simp only [oneofCode, bind_ok, hab, hpush, hlp]
    · simp only [oneofSpec, tag, hout2, hout1, List.append_assoc]
      rfl

private def guardSpec : Option descriptor.Permission → List Std.U8
  | none => tag 45
  | some guard => tag 103 ++ permissionSpec guard

private def guardCode (out : alloc.vec.Vec Std.U8) :
    Option descriptor.Permission → Result (alloc.vec.Vec Std.U8)
  | none => alloc.vec.Vec.push out (⟨45, by decide⟩ : Std.U8)
  | some guard => do
      let out1 ← alloc.vec.Vec.push out (⟨103, by decide⟩ : Std.U8)
      descriptor.push_etag_permission out1 guard

private theorem guardCode_exact (out : alloc.vec.Vec Std.U8)
    (guard : Option descriptor.Permission)
    (hroom : out.val.length + (guardSpec guard).length + 21 <
      UScalarTy.Usize.size) :
    ∃ out1, guardCode out guard = .ok out1 ∧
      out1.val = out.val ++ guardSpec guard := by
  cases guard with
  | none =>
    have hlen : (guardSpec none).length = 1 := rfl
    obtain ⟨out1, h, hval⟩ := push_exact out (⟨45, by decide⟩ : Std.U8)
      (by rw [hlen] at hroom; omega)
    exact ⟨out1, by simpa [guardCode] using h,
      by simpa [guardSpec, tag, nbyte] using hval⟩
  | some guard1 =>
    have hlen : (guardSpec (some guard1)).length =
        1 + (permissionSpec guard1).length := by
      simp [guardSpec, tag]; omega
    rw [hlen] at hroom
    obtain ⟨out1, hpush, hout1⟩ :=
      push_exact out (⟨103, by decide⟩ : Std.U8) (by omega)
    have hout1len : out1.val.length = out.val.length + 1 := by
      rw [hout1, List.length_append, List.length_singleton]
    obtain ⟨out2, hperm, hout2⟩ :=
      push_etag_permission_exact out1 guard1 (by rw [hout1len]; omega)
    refine ⟨out2, ?_, ?_⟩
    · simp only [guardCode, bind_ok, hpush, hperm]
    · simp only [guardSpec, tag, hout2, hout1, List.append_assoc]
      rfl

private theorem writerFieldSpec_length_eq (field : guards.Field) :
    (writerFieldSpec field).length =
      (lenPrefixed field.path.val).length + 1 + 1 + 1 + 1 +
      (oneofSpec field.oneof).length + (guardSpec field.guard).length := by
  rcases field with ⟨path, message, collection, map, output_only, oneof, guard⟩
  cases oneof <;> cases guard <;>
    simp [writerFieldSpec, flag, oneofSpec, guardSpec, tag, List.length_append] <;>
    omega

private def writerFieldCode (out : alloc.vec.Vec Std.U8) (field : guards.Field) :
    Result (alloc.vec.Vec Std.U8) := do
  let s ← name.Text.as_bytes field.path
  let out1 ← descriptor.push_len_prefixed out s
  let out2 ← if field.message then alloc.vec.Vec.push out1 (⟨109, by decide⟩ : Std.U8)
              else alloc.vec.Vec.push out1 (⟨115, by decide⟩ : Std.U8)
  let out3 ← if field.collection then alloc.vec.Vec.push out2 (⟨99, by decide⟩ : Std.U8)
              else alloc.vec.Vec.push out2 (⟨49, by decide⟩ : Std.U8)
  let out4 ← if field.map then alloc.vec.Vec.push out3 (⟨109, by decide⟩ : Std.U8)
              else alloc.vec.Vec.push out3 (⟨49, by decide⟩ : Std.U8)
  let out5 ← if field.output_only then alloc.vec.Vec.push out4 (⟨111, by decide⟩ : Std.U8)
              else alloc.vec.Vec.push out4 (⟨119, by decide⟩ : Std.U8)
  let out6 ← oneofCode out5 field.oneof
  guardCode out6 field.guard

private theorem writerFieldCode_exact (out : alloc.vec.Vec Std.U8) (field : guards.Field)
    (hroom : out.val.length + (writerFieldSpec field).length + 21 <
      UScalarTy.Usize.size) :
    ∃ out1, writerFieldCode out field = .ok out1 ∧
      out1.val = out.val ++ writerFieldSpec field := by
  rw [writerFieldSpec_length_eq] at hroom
  have hab : name.Text.as_bytes field.path = Result.ok field.path := rfl
  obtain ⟨out1, hpath, hout1⟩ :=
    push_len_prefixed_exact out field.path (by omega)
  have hout1len : out1.val.length =
      out.val.length + (lenPrefixed field.path.val).length := by
    rw [hout1, List.length_append]
  obtain ⟨out2, hmsg, hout2⟩ :=
    if_push_flag_exact out1 field.message 109 115 (by decide) (by decide)
      (by rw [hout1len]; omega)
  have hout2len : out2.val.length = out1.val.length + 1 := by
    rw [hout2, List.length_append, flag_length]
  obtain ⟨out3, hcol, hout3⟩ :=
    if_push_flag_exact out2 field.collection 99 49 (by decide) (by decide)
      (by rw [hout2len, hout1len]; omega)
  have hout3len : out3.val.length = out2.val.length + 1 := by
    rw [hout3, List.length_append, flag_length]
  obtain ⟨out4, hmap, hout4⟩ :=
    if_push_flag_exact out3 field.map 109 49 (by decide) (by decide)
      (by rw [hout3len, hout2len, hout1len]; omega)
  have hout4len : out4.val.length = out3.val.length + 1 := by
    rw [hout4, List.length_append, flag_length]
  obtain ⟨out5, houtonly, hout5⟩ :=
    if_push_flag_exact out4 field.output_only 111 119 (by decide) (by decide)
      (by rw [hout4len, hout3len, hout2len, hout1len]; omega)
  have hout5len : out5.val.length = out4.val.length + 1 := by
    rw [hout5, List.length_append, flag_length]
  obtain ⟨out6, honeof, hout6⟩ :=
    oneofCode_exact out5 field.oneof (by rw [hout5len, hout4len, hout3len, hout2len, hout1len]; omega)
  have hout6len : out6.val.length =
      out5.val.length + (oneofSpec field.oneof).length := by
    rw [hout6, List.length_append]
  obtain ⟨out7, hguard, hout7⟩ :=
    guardCode_exact out6 field.guard
      (by rw [hout6len, hout5len, hout4len, hout3len, hout2len, hout1len]; omega)
  refine ⟨out7, ?_, ?_⟩
  · cases hmm : field.message <;> cases hcc : field.collection <;>
      cases hmap' : field.map <;> cases hoo : field.output_only <;>
      simp_all [writerFieldCode]
  · simp only [writerFieldSpec, oneofSpec, guardSpec, tag, hout7, hout6, hout5, hout4,
      hout3, hout2, hout1, List.append_assoc]


private theorem if_bind_ok {β γ : Type} {cond : Bool} {a b : Result β}
    {k : β → Result γ} {out : β}
    (h : (if cond then a else b) = Result.ok out) :
    (if cond then a >>= k else b >>= k) = k out := by
  cases cond <;> simp_all

private theorem option_match_bind_ok {α β γ : Type} {opt : Option α}
    {a : Result β} {f : α → Result β} {k : β → Result γ} {out : β}
    (h : (match opt with | none => a | some x => f x) = Result.ok out) :
    (match opt with | none => a >>= k | some x => f x >>= k) = k out := by
  cases opt <;> simp_all

private theorem push_etag_writer_loop_exact (out : alloc.vec.Vec Std.U8)
    (v : alloc.vec.Vec guards.Field)
    (hroom : out.val.length +
      (v.val.flatMap writerFieldSpec).length + 21 < UScalarTy.Usize.size) :
    ∃ out', descriptor.push_etag_writer_loop0 out v (⟨0, by decide⟩ : Std.Usize) = .ok out' ∧
      out'.val = out.val ++ v.val.flatMap writerFieldSpec := by
  let step := writerFieldSpec
  let loopBody := fun state : alloc.vec.Vec Std.U8 × Std.Usize =>
    descriptor.push_etag_writer_loop0.body v state.1 state.2
  have hdone : ∀ (out0 : alloc.vec.Vec Std.U8) (i : Std.Usize),
      i.val = v.val.length → loopBody (out0, i) = Result.ok (ControlFlow.done out0) := by
    intro out0 i hi
    have hnot : ¬ i < alloc.vec.Vec.len v := by
      change ¬ i.val < v.val.length; omega
    simp [loopBody, descriptor.push_etag_writer_loop0.body, hnot]
  have hstep : ∀ (x : guards.Field) (rest : List guards.Field) (i : Std.Usize)
      (out0 : alloc.vec.Vec Std.U8),
      i.val < v.val.length → v.val.drop i.val = x :: rest →
      out0.val.length + (step x).length + 21 < UScalarTy.Usize.size →
      ∃ out0' : alloc.vec.Vec Std.U8, ∃ j : Std.Usize,
        j.val = i.val + 1 ∧ loopBody (out0, i) = Result.ok (ControlFlow.cont (out0', j)) ∧
        out0'.val = out0.val ++ step x := by
    intro x rest i out0 hi hdrop hroomStep
    have hcond : i < alloc.vec.Vec.len v := hi
    have hhead := drop_head_eq hi hdrop
    have hidx : alloc.vec.Vec.index
        (core.slice.index.SliceIndexUsizeSlice guards.Field) v i = Result.ok x := by
      apply Slice.index_usize_eq_ok_iff.mpr
      exact ⟨hi, hhead.1⟩
    have hfitNext : i.val + 1 < UScalarTy.Usize.size := by
      have := v.bound; omega
    let j : Std.Usize := ⟨i.val + 1, hfitNext⟩
    have hnext : i + (⟨1, by decide⟩ : Std.Usize) = Result.ok j :=
      UScalar.add_of_lt i (⟨1, by decide⟩ : Std.Usize) hfitNext
    have hroomF : out0.val.length + (writerFieldSpec x).length + 21 <
        UScalarTy.Usize.size := by simpa [step] using hroomStep
    rw [writerFieldSpec_length_eq] at hroomF
    have hab : name.Text.as_bytes x.path = Result.ok x.path := rfl
    obtain ⟨out1, hpath, hout1⟩ :=
      push_len_prefixed_exact out0 x.path (by omega)
    have hout1len : out1.val.length =
        out0.val.length + (lenPrefixed x.path.val).length := by
      rw [hout1, List.length_append]
    obtain ⟨out2, hmsg, hout2⟩ :=
      if_push_flag_exact out1 x.message 109 115 (by decide) (by decide)
        (by rw [hout1len]; omega)
    have hout2len : out2.val.length = out1.val.length + 1 := by
      rw [hout2, List.length_append, flag_length]
    obtain ⟨out3, hcol, hout3⟩ :=
      if_push_flag_exact out2 x.collection 99 49 (by decide) (by decide)
        (by rw [hout2len, hout1len]; omega)
    have hout3len : out3.val.length = out2.val.length + 1 := by
      rw [hout3, List.length_append, flag_length]
    obtain ⟨out4, hmap, hout4⟩ :=
      if_push_flag_exact out3 x.map 109 49 (by decide) (by decide)
        (by rw [hout3len, hout2len, hout1len]; omega)
    have hout4len : out4.val.length = out3.val.length + 1 := by
      rw [hout4, List.length_append, flag_length]
    obtain ⟨out5, houtonly, hout5⟩ :=
      if_push_flag_exact out4 x.output_only 111 119 (by decide) (by decide)
        (by rw [hout4len, hout3len, hout2len, hout1len]; omega)
    have hout5len : out5.val.length = out4.val.length + 1 := by
      rw [hout5, List.length_append, flag_length]
    have hout5len' : out5.val.length =
        out0.val.length + (lenPrefixed x.path.val).length + 4 := by
      rw [hout5len, hout4len, hout3len, hout2len, hout1len]
    cases hopt : x.oneof with
    | none =>
      rw [hopt] at hroomF
      simp only [oneofSpec, tag, List.length_singleton] at hroomF
      have roomOneof : out5.val.length + 1 + 21 < UScalarTy.Usize.size := by
        rw [hout5len']; omega
      obtain ⟨o6, hpushO, ho6⟩ :=
        push_exact out5 (⟨48, by decide⟩ : Std.U8) (by omega)
      have ho6len : o6.val.length = out5.val.length + 1 := by
        rw [ho6, List.length_append, List.length_singleton]
      cases hg : x.guard with
      | none =>
        rw [hg] at hroomF
        simp only [guardSpec, tag, List.length_singleton] at hroomF
        have roomG : o6.val.length + 1 + 21 < UScalarTy.Usize.size := by
          rw [ho6len, hout5len']; omega
        obtain ⟨o7, hpushG, ho7⟩ :=
          push_exact o6 (⟨45, by decide⟩ : Std.U8) (by omega)
        have hbody : loopBody (out0, i) = Result.ok (ControlFlow.cont (o7, j)) := by
          simp only [loopBody, descriptor.push_etag_writer_loop0.body, hcond, ite_true, bind_ok, hidx]
          simp only [hab, hpath, bind_ok]
          rw [if_bind_ok hmsg, if_bind_ok hcol, if_bind_ok hmap, if_bind_ok houtonly]
          simp only [hopt, hg, bind_ok, hpushO, hpushG, hnext]
        refine ⟨o7, j, rfl, hbody, ?_⟩
        simp only [step, writerFieldSpec, tag, hopt, hg, ho7, ho6,
          hout5, hout4, hout3, hout2, hout1, List.append_assoc]
        rfl
      | some guard =>
        rw [hg] at hroomF
        simp only [guardSpec, tag, List.length_append, List.length_singleton] at hroomF
        have roomTag : o6.val.length + 1 + 21 < UScalarTy.Usize.size := by
          rw [ho6len, hout5len']; omega
        obtain ⟨o7, hpushG, ho7⟩ :=
          push_exact o6 (⟨103, by decide⟩ : Std.U8) (by omega)
        have ho7len : o7.val.length = o6.val.length + 1 := by
          rw [ho7, List.length_append, List.length_singleton]
        obtain ⟨o8, hperm, ho8⟩ :=
          push_etag_permission_exact o7 guard
            (by rw [ho7len, ho6len, hout5len']; omega)
        have hbody : loopBody (out0, i) = Result.ok (ControlFlow.cont (o8, j)) := by
          simp only [loopBody, descriptor.push_etag_writer_loop0.body, hcond, ite_true, bind_ok, hidx]
          simp only [hab, hpath, bind_ok]
          rw [if_bind_ok hmsg, if_bind_ok hcol, if_bind_ok hmap, if_bind_ok houtonly]
          simp only [hopt, hg, bind_ok, hpushO, hpushG, hperm, hnext]
        refine ⟨o8, j, rfl, hbody, ?_⟩
        simp only [step, writerFieldSpec, tag, hopt, hg, ho8, ho7,
          ho6, hout5, hout4, hout3, hout2, hout1, List.append_assoc]
        rfl
    | some oneof =>
      rw [hopt] at hroomF
      simp only [oneofSpec, tag, List.length_append, List.length_singleton] at hroomF
      have roomTagO : out5.val.length + 1 + 21 < UScalarTy.Usize.size := by
        rw [hout5len']; omega
      obtain ⟨o5a, hpushO, ho5a⟩ :=
        push_exact out5 (⟨49, by decide⟩ : Std.U8) (by omega)
      have ho5alen : o5a.val.length = out5.val.length + 1 := by
        rw [ho5a, List.length_append, List.length_singleton]
      have habOneof : name.Text.as_bytes oneof = Result.ok oneof := rfl
      obtain ⟨o6, hlenOneof, ho6⟩ :=
        push_len_prefixed_exact o5a oneof
          (by rw [ho5alen, hout5len']; omega)
      have ho6len : o6.val.length =
          o5a.val.length + (lenPrefixed oneof.val).length := by
        rw [ho6, List.length_append]
      cases hg : x.guard with
      | none =>
        rw [hg] at hroomF
        simp only [guardSpec, tag, List.length_singleton] at hroomF
        have roomG : o6.val.length + 1 + 21 < UScalarTy.Usize.size := by
          rw [ho6len, ho5alen, hout5len']; omega
        obtain ⟨o7, hpushG, ho7⟩ :=
          push_exact o6 (⟨45, by decide⟩ : Std.U8) (by omega)
        have hbody : loopBody (out0, i) = Result.ok (ControlFlow.cont (o7, j)) := by
          simp only [loopBody, descriptor.push_etag_writer_loop0.body, hcond, ite_true, bind_ok, hidx]
          simp only [hab, hpath, bind_ok]
          rw [if_bind_ok hmsg, if_bind_ok hcol, if_bind_ok hmap, if_bind_ok houtonly]
          simp only [hopt, hg, bind_ok, hpushO, habOneof, hlenOneof, hpushG, hnext]
        refine ⟨o7, j, rfl, hbody, ?_⟩
        simp only [step, writerFieldSpec, tag, hopt, hg, ho7, ho6,
          ho5a, hout5, hout4, hout3, hout2, hout1, List.append_assoc]
        rfl
      | some guard =>
        rw [hg] at hroomF
        simp only [guardSpec, tag, List.length_append, List.length_singleton] at hroomF
        have roomTag : o6.val.length + 1 + 21 < UScalarTy.Usize.size := by
          rw [ho6len, ho5alen, hout5len']; omega
        obtain ⟨o7, hpushG, ho7⟩ :=
          push_exact o6 (⟨103, by decide⟩ : Std.U8) (by omega)
        have ho7len : o7.val.length = o6.val.length + 1 := by
          rw [ho7, List.length_append, List.length_singleton]
        obtain ⟨o8, hperm, ho8⟩ :=
          push_etag_permission_exact o7 guard
            (by rw [ho7len, ho6len, ho5alen, hout5len']; omega)
        have hbody : loopBody (out0, i) = Result.ok (ControlFlow.cont (o8, j)) := by
          simp only [loopBody, descriptor.push_etag_writer_loop0.body, hcond, ite_true, bind_ok, hidx]
          simp only [hab, hpath, bind_ok]
          rw [if_bind_ok hmsg, if_bind_ok hcol, if_bind_ok hmap, if_bind_ok houtonly]
          simp only [hopt, hg, bind_ok, hpushO, habOneof, hlenOneof, hpushG, hperm, hnext]
        refine ⟨o8, j, rfl, hbody, ?_⟩
        simp only [step, writerFieldSpec, tag, hopt, hg, ho8, ho7,
          ho6, ho5a, hout5, hout4, hout3, hout2, hout1, List.append_assoc]
        rfl
  obtain ⟨out', hloop, hout⟩ :=
    indexed_loop_exact_loop v loopBody step hdone hstep out (by simpa [loopBody, step] using hroom)
  refine ⟨out', ?_, hout⟩
  change loop loopBody (out, (⟨0, by decide⟩ : Std.Usize)) = Result.ok out'
  exact hloop

private theorem writerFieldSpec_length_pos (field : guards.Field) :
    1 ≤ (writerFieldSpec field).length := by
  unfold writerFieldSpec
  have h := lenPrefixed_length_pos field.path.val
  simp only [List.length_append]
  omega

private def writerRestSpec (writer : guards.Writer) : List Std.U8 :=
  flag writer.upsert_declared 49 48 ++ lenPrefixed writer.body.val ++
    bindingSpec writer.binding ++ decBytes writer.fields.val.length ++ tag 123 ++
    writer.fields.val.flatMap writerFieldSpec ++ tag 125

private def writerRestCode (writer : guards.Writer) (out1 : alloc.vec.Vec Std.U8) :
    Result (alloc.vec.Vec Std.U8) := do
  let out2 ← if writer.upsert_declared then alloc.vec.Vec.push out1 (⟨49, by decide⟩ : Std.U8)
              else alloc.vec.Vec.push out1 (⟨48, by decide⟩ : Std.U8)
  let s ← name.Text.as_bytes writer.body
  let out3 ← descriptor.push_len_prefixed out2 s
  let out4 ← descriptor.push_etag_binding out3 writer.binding
  let i := alloc.vec.Vec.len writer.fields
  let out5 ← descriptor.push_usize_dec out4 i
  let out6 ← alloc.vec.Vec.push out5 (⟨123, by decide⟩ : Std.U8)
  let out7 ← descriptor.push_etag_writer_loop0 out6 writer.fields (⟨0, by decide⟩ : Std.Usize)
  alloc.vec.Vec.push out7 (⟨125, by decide⟩ : Std.U8)

private theorem writerRestCode_exact (writer : guards.Writer)
    (out1 : alloc.vec.Vec Std.U8)
    (hroom : out1.val.length + (writerRestSpec writer).length + 21 <
      UScalarTy.Usize.size) :
    ∃ out8, writerRestCode writer out1 = Result.ok out8 ∧
      out8.val = out1.val ++ writerRestSpec writer := by
  have hlen : (writerRestSpec writer).length =
      1 + (lenPrefixed writer.body.val).length + (bindingSpec writer.binding).length +
      (decBytes writer.fields.val.length).length + 1 +
      (writer.fields.val.flatMap writerFieldSpec).length + 1 := by
    simp [writerRestSpec, flag, tag, List.length_append]
    omega
  rw [hlen] at hroom
  obtain ⟨out2, hflag, hout2⟩ :=
    if_push_flag_exact out1 writer.upsert_declared 49 48 (by decide) (by decide)
      (by omega)
  have hout2len : out2.val.length = out1.val.length + 1 := by
    rw [hout2, List.length_append, flag_length]
  have hab : name.Text.as_bytes writer.body = Result.ok writer.body := rfl
  obtain ⟨out3, hlenpref, hout3⟩ :=
    push_len_prefixed_exact out2 writer.body (by rw [hout2len]; omega)
  have hout3len : out3.val.length =
      out2.val.length + (lenPrefixed writer.body.val).length := by
    rw [hout3, List.length_append]
  obtain ⟨out4, hbind, hout4⟩ :=
    push_etag_binding_exact out3 writer.binding
      (by rw [hout3len, hout2len]; omega)
  have hout4len : out4.val.length =
      out3.val.length + (bindingSpec writer.binding).length := by
    rw [hout4, List.length_append]
  have hcountLe : writer.fields.val.length ≤
      (writer.fields.val.flatMap writerFieldSpec).length := by
    exact flatMap_length_ge writer.fields.val writerFieldSpec
      (fun f => writerFieldSpec_length_pos f)
  have hdecRoom : out4.val.length + (decBytes writer.fields.val.length).length <
      UScalarTy.Usize.size := by
    rw [hout4len, hout3len, hout2len]; omega
  have hbudget : (Slice.len writer.fields).val + 21 ≤ UScalarTy.Usize.size := by
    show writer.fields.val.length + 21 ≤ UScalarTy.Usize.size
    omega
  obtain ⟨out5, hpushDec, hout5⟩ :=
    push_usize_dec_exact out4 (Slice.len writer.fields)
      (by simpa using hbudget) (by simpa using hdecRoom)
  have hout5' : out5.val = out4.val ++ decBytes writer.fields.val.length := by
    simpa [Slice.len] using hout5
  have hout5len : out5.val.length =
      out4.val.length + (decBytes writer.fields.val.length).length := by
    rw [hout5', List.length_append]
  have hpushDecV : descriptor.push_usize_dec out4 (alloc.vec.Vec.len writer.fields) =
      Result.ok out5 := by
    simpa [Slice.len, alloc.vec.Vec.len] using hpushDec
  have roomOpen : out5.val.length + 1 + 21 < UScalarTy.Usize.size := by
    rw [hout5len, hout4len, hout3len, hout2len]; omega
  obtain ⟨out6, hpushOpen, hout6⟩ :=
    push_exact out5 (⟨123, by decide⟩ : Std.U8) (by omega)
  have hout6len : out6.val.length = out5.val.length + 1 := by
    rw [hout6, List.length_append, List.length_singleton]
  have roomLoop : out6.val.length +
      (writer.fields.val.flatMap writerFieldSpec).length + 21 < UScalarTy.Usize.size := by
    rw [hout6len, hout5len, hout4len, hout3len, hout2len]; omega
  obtain ⟨out7, hloop, hout7⟩ :=
    push_etag_writer_loop_exact out6 writer.fields (by simpa using roomLoop)
  have hout7len : out7.val.length = out6.val.length +
      (writer.fields.val.flatMap writerFieldSpec).length := by
    rw [hout7, List.length_append]
  have roomClose : out7.val.length + 1 < UScalarTy.Usize.size := by
    rw [hout7len, hout6len, hout5len, hout4len, hout3len, hout2len]; omega
  obtain ⟨out8, hpushClose, hout8⟩ :=
    push_exact out7 (⟨125, by decide⟩ : Std.U8) roomClose
  have hexec : writerRestCode writer out1 = Result.ok out8 := by
    simp only [writerRestCode]
    rw [if_bind_ok hflag]
    simp only [hab, hlenpref, hbind, hpushDecV, hpushOpen, hloop, hpushClose, bind_ok]
  refine ⟨out8, hexec, ?_⟩
  simp only [writerRestSpec, tag, hout8, hout7, hout6, hout5', hout4, hout3, hout2,
    List.append_assoc]
  rfl

private theorem writer_loop1_eq_loop0 :
    descriptor.push_etag_writer_loop1 = descriptor.push_etag_writer_loop0 := rfl
private theorem writer_loop2_eq_loop0 :
    descriptor.push_etag_writer_loop2 = descriptor.push_etag_writer_loop0 := rfl
private theorem writer_loop3_eq_loop0 :
    descriptor.push_etag_writer_loop3 = descriptor.push_etag_writer_loop0 := rfl
private theorem writer_loop4_eq_loop0 :
    descriptor.push_etag_writer_loop4 = descriptor.push_etag_writer_loop0 := rfl
private theorem writer_loop5_eq_loop0 :
    descriptor.push_etag_writer_loop5 = descriptor.push_etag_writer_loop0 := rfl

private def writerOpCode (out : alloc.vec.Vec Std.U8) :
    guards.Write → Result (alloc.vec.Vec Std.U8)
  | .Create => alloc.vec.Vec.push out (⟨67, by decide⟩ : Std.U8)
  | .Update => alloc.vec.Vec.push out (⟨85, by decide⟩ : Std.U8)
  | .Replace => alloc.vec.Vec.push out (⟨82, by decide⟩ : Std.U8)

private theorem push_etag_writer_some_eq (out : alloc.vec.Vec Std.U8)
    (writer : guards.Writer) :
    descriptor.push_etag_writer out (some writer) =
      (writerOpCode out writer.operation >>= fun out1 => writerRestCode writer out1) := by
  cases hop : writer.operation <;> cases hup : writer.upsert_declared <;>
    simp [descriptor.push_etag_writer, writerOpCode, writerRestCode, hop, hup,
      writer_loop1_eq_loop0, writer_loop2_eq_loop0, writer_loop3_eq_loop0,
      writer_loop4_eq_loop0, writer_loop5_eq_loop0] <;>
    rfl

theorem push_etag_writer_exact (out : alloc.vec.Vec Std.U8)
    (writer : Option guards.Writer)
    (hroom : out.val.length + (writerSpec writer).length + 21 <
      UScalarTy.Usize.size) :
    ∃ out', descriptor.push_etag_writer out writer = .ok out' ∧
      out'.val = out.val ++ writerSpec writer := by
  cases writer with
  | none =>
    have hlen : (writerSpec none).length = 1 := rfl
    obtain ⟨out', h, hval⟩ := push_exact out (⟨45, by decide⟩ : Std.U8)
      (by rw [hlen] at hroom; omega)
    exact ⟨out', by simpa [descriptor.push_etag_writer] using h,
      by simpa [writerSpec, tag, nbyte] using hval⟩
  | some writer1 =>
    have hlenSpec : (writerSpec (some writer1)).length =
        1 + (writerRestSpec writer1).length := by
      simp [writerSpec, writerRestSpec, flag, tag, List.length_append]
      omega
    rw [hlenSpec] at hroom
    have roomOp : out.val.length + 1 + 21 < UScalarTy.Usize.size := by omega
    obtain ⟨out1, hpushOp, hout1⟩ :=
      push_exact out (writeByte writer1.operation) (by omega)
    have hout1len : out1.val.length = out.val.length + 1 := by
      rw [hout1, List.length_append, List.length_singleton]
    obtain ⟨out8, hrest, hout8⟩ :=
      writerRestCode_exact writer1 out1 (by rw [hout1len]; omega)
    have hopExec : writerOpCode out writer1.operation = Result.ok out1 := by
      cases hop : writer1.operation with
      | Create =>
        rw [hop] at hpushOp
        simpa [writerOpCode, writeByte, nbyte] using hpushOp
      | Update =>
        rw [hop] at hpushOp
        simpa [writerOpCode, writeByte, nbyte] using hpushOp
      | Replace =>
        rw [hop] at hpushOp
        simpa [writerOpCode, writeByte, nbyte] using hpushOp
    have hexec : descriptor.push_etag_writer out (some writer1) = Result.ok out8 := by
      rw [push_etag_writer_some_eq out writer1]
      simp only [hopExec, bind_ok, hrest]
    refine ⟨out8, hexec, ?_⟩
    simp only [writerSpec, writerRestSpec, hout8, hout1, List.append_assoc]

private theorem methodSpec_length_eq (m : descriptor.Method) :
    (methodSpec m).length =
      (lenPrefixed m.rpc.val).length + (lenPrefixed m.input.val).length +
      (dispositionSpec m.disposition).length + 1 + 1 +
      (requirementsSpec m.requirements).length + (itemFilterSpec m.item_filter).length +
      (batchSpec m.batch).length + (addressSpec m.address).length +
      (writerSpec m.writer).length := by
  simp [methodSpec, flag, List.length_append]
  omega

private theorem methodSpec_length_pos (m : descriptor.Method) :
    1 ≤ (methodSpec m).length := by
  unfold methodSpec
  have h := lenPrefixed_length_pos m.rpc.val
  simp only [List.length_append]
  omega

private theorem methods_loop_body_exact (methods : Slice descriptor.Method)
    (out : alloc.vec.Vec Std.U8) (i : Std.Usize) (x : descriptor.Method)
    (hi : i.val < methods.val.length) (hdrop : methods.val.drop i.val = x :: _rest)
    (hroom : out.val.length + (methodSpec x).length + 21 < UScalarTy.Usize.size) :
    ∃ j : Std.Usize, j.val = i.val + 1 ∧
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice descriptor.Method) methods i =
        Result.ok x ∧
      ∃ out10, descriptor.push_etag_methods_loop.body methods out i =
          Result.ok (ControlFlow.cont (out10, j)) ∧
        out10.val = out.val ++ methodSpec x := by
  have hhead := drop_head_eq hi hdrop
  have hidx : Slice.index_usize methods i = Result.ok x := by
    apply Slice.index_usize_eq_ok_iff.mpr
    exact ⟨hi, hhead.1⟩
  have hfitNext : i.val + 1 < UScalarTy.Usize.size := by
    have := methods.bound; omega
  let j : Std.Usize := ⟨i.val + 1, hfitNext⟩
  have hnext : i + (⟨1, by decide⟩ : Std.Usize) = Result.ok j :=
    UScalar.add_of_lt i (⟨1, by decide⟩ : Std.Usize) hfitNext
  rw [methodSpec_length_eq] at hroom
  have habRpc : name.Text.as_bytes x.rpc = Result.ok x.rpc := rfl
  obtain ⟨out1, hlenRpc, hout1⟩ :=
    push_len_prefixed_exact out x.rpc (by omega)
  have hout1len : out1.val.length = out.val.length + (lenPrefixed x.rpc.val).length := by
    rw [hout1, List.length_append]
  have habIn : name.Text.as_bytes x.input = Result.ok x.input := rfl
  obtain ⟨out2, hlenIn, hout2⟩ :=
    push_len_prefixed_exact out1 x.input (by rw [hout1len]; omega)
  have hout2len : out2.val.length = out1.val.length + (lenPrefixed x.input.val).length := by
    rw [hout2, List.length_append]
  obtain ⟨out3, hdisp, hout3⟩ :=
    push_etag_disposition_exact out2 x.disposition (by rw [hout2len, hout1len]; omega)
  have hout3len : out3.val.length = out2.val.length + (dispositionSpec x.disposition).length := by
    rw [hout3, List.length_append]
  obtain ⟨out4, hpushEffect, hout4⟩ :=
    push_exact out3 (effectByte x.effect) (by rw [hout3len, hout2len, hout1len]; omega)
  have hout4len : out4.val.length = out3.val.length + 1 := by
    rw [hout4, List.length_append, List.length_singleton]
  obtain ⟨out5, hstream, hout5⟩ :=
    if_push_flag_exact out4 x.server_streaming 83 85 (by decide) (by decide)
      (by rw [hout4len, hout3len, hout2len, hout1len]; omega)
  have hout5len : out5.val.length = out4.val.length + 1 := by
    rw [hout5, List.length_append, flag_length]
  obtain ⟨out6, hreq, hout6⟩ :=
    push_etag_requirements_exact out5 x.requirements
      (by rw [hout5len, hout4len, hout3len, hout2len, hout1len]; omega)
  have hout6len : out6.val.length = out5.val.length + (requirementsSpec x.requirements).length := by
    rw [hout6, List.length_append]
  obtain ⟨out7, hfilter, hout7⟩ :=
    push_etag_item_filter_exact out6 x.item_filter
      (by rw [hout6len, hout5len, hout4len, hout3len, hout2len, hout1len]; omega)
  have hout7len : out7.val.length = out6.val.length + (itemFilterSpec x.item_filter).length := by
    rw [hout7, List.length_append]
  obtain ⟨out8, hbatch, hout8⟩ :=
    push_etag_batch_exact out7 x.batch
      (by rw [hout7len, hout6len, hout5len, hout4len, hout3len, hout2len, hout1len]; omega)
  have hout8len : out8.val.length = out7.val.length + (batchSpec x.batch).length := by
    rw [hout8, List.length_append]
  obtain ⟨out9, haddr, hout9⟩ :=
    push_etag_address_exact out8 x.address
      (by rw [hout8len, hout7len, hout6len, hout5len, hout4len, hout3len, hout2len,
        hout1len]; omega)
  have hout9len : out9.val.length = out8.val.length + (addressSpec x.address).length := by
    rw [hout9, List.length_append]
  obtain ⟨out10, hwriter, hout10⟩ :=
    push_etag_writer_exact out9 x.writer
      (by rw [hout9len, hout8len, hout7len, hout6len, hout5len, hout4len, hout3len,
        hout2len, hout1len]; omega)
  have hcond : i < Slice.len methods := hi
  have hbody : descriptor.push_etag_methods_loop.body methods out i =
      Result.ok (ControlFlow.cont (out10, j)) := by
    simp only [descriptor.push_etag_methods_loop.body, hcond, ite_true, bind_ok, hidx,
      habRpc, hlenRpc, habIn, hlenIn, hdisp]
    cases heff : x.effect with
    | ReadOnly =>
      have hpe : alloc.vec.Vec.push out3 (⟨82, by decide⟩ : Std.U8) = Result.ok out4 := by
        simpa [heff, effectByte, nbyte] using hpushEffect
      simp only [hpe, bind_ok]
      rw [if_bind_ok hstream]
      simp only [hreq, hfilter, hbatch, haddr, hwriter, hnext, alloc.vec.Vec.deref_eq, bind_ok]
    | Mutating =>
      have hpe : alloc.vec.Vec.push out3 (⟨87, by decide⟩ : Std.U8) = Result.ok out4 := by
        simpa [heff, effectByte, nbyte] using hpushEffect
      simp only [hpe, bind_ok]
      rw [if_bind_ok hstream]
      simp only [hreq, hfilter, hbatch, haddr, hwriter, hnext, alloc.vec.Vec.deref_eq, bind_ok]
    | Destructive =>
      have hpe : alloc.vec.Vec.push out3 (⟨68, by decide⟩ : Std.U8) = Result.ok out4 := by
        simpa [heff, effectByte, nbyte] using hpushEffect
      simp only [hpe, bind_ok]
      rw [if_bind_ok hstream]
      simp only [hreq, hfilter, hbatch, haddr, hwriter, hnext, alloc.vec.Vec.deref_eq, bind_ok]
    | Unknown =>
      have hpe : alloc.vec.Vec.push out3 (⟨85, by decide⟩ : Std.U8) = Result.ok out4 := by
        simpa [heff, effectByte, nbyte] using hpushEffect
      simp only [hpe, bind_ok]
      rw [if_bind_ok hstream]
      simp only [hreq, hfilter, hbatch, haddr, hwriter, hnext, alloc.vec.Vec.deref_eq, bind_ok]
  refine ⟨j, rfl, hidx, out10, hbody, ?_⟩
  simp only [methodSpec, flag, hout10, hout9, hout8, hout7, hout6, hout5, hout4, hout3,
    hout2, hout1, List.append_assoc]

private theorem push_etag_methods_loop_exact (out : alloc.vec.Vec Std.U8)
    (methods : Slice descriptor.Method)
    (hroom : out.val.length + (methods.val.flatMap methodSpec).length + 21 <
      UScalarTy.Usize.size) :
    ∃ out', descriptor.push_etag_methods_loop out methods (⟨0, by decide⟩ : Std.Usize) =
        .ok out' ∧
      out'.val = out.val ++ methods.val.flatMap methodSpec := by
  let step := methodSpec
  let loopBody := fun state : alloc.vec.Vec Std.U8 × Std.Usize =>
    descriptor.push_etag_methods_loop.body methods state.1 state.2
  have hdone : ∀ (out0 : alloc.vec.Vec Std.U8) (i : Std.Usize),
      i.val = methods.val.length → loopBody (out0, i) = Result.ok (ControlFlow.done out0) := by
    intro out0 i hi
    have hnot : ¬ i < Slice.len methods := by
      change ¬ i.val < methods.val.length; omega
    simp [loopBody, descriptor.push_etag_methods_loop.body, hnot]
  have hstep : ∀ (x : descriptor.Method) (rest : List descriptor.Method) (i : Std.Usize)
      (out0 : alloc.vec.Vec Std.U8),
      i.val < methods.val.length → methods.val.drop i.val = x :: rest →
      out0.val.length + (step x).length + 21 < UScalarTy.Usize.size →
      ∃ out0' : alloc.vec.Vec Std.U8, ∃ j : Std.Usize,
        j.val = i.val + 1 ∧ loopBody (out0, i) = Result.ok (ControlFlow.cont (out0', j)) ∧
        out0'.val = out0.val ++ step x := by
    intro x rest i out0 hi hdrop hroomStep
    obtain ⟨j, hj, _, out10, hbody, hval⟩ :=
      methods_loop_body_exact methods out0 i x hi hdrop (by simpa [step] using hroomStep)
    refine ⟨out10, j, hj, ?_, by simpa [step, methodSpec] using hval⟩
    simpa [loopBody] using hbody
  obtain ⟨out', hloop, hout⟩ :=
    indexed_loop_exact_loop methods loopBody step hdone hstep out
      (by simpa [loopBody, step] using hroom)
  refine ⟨out', ?_, hout⟩
  change loop loopBody (out, (⟨0, by decide⟩ : Std.Usize)) = Result.ok out'
  exact hloop

theorem push_etag_methods_exact (out : alloc.vec.Vec Std.U8) (methods : Slice descriptor.Method)
    (hroom : out.val.length + (methodsSpec methods).length + 21 < UScalarTy.Usize.size) :
    ∃ out', descriptor.push_etag_methods out methods = .ok out' ∧
      out'.val = out.val ++ methodsSpec methods := by
  let n := methods.val.length
  have hlenSpec : (methodsSpec methods).length =
      1 + (decBytes n).length + 1 + (methods.val.flatMap methodSpec).length + 1 := by
    simp [methodsSpec, n, tag, List.length_append]
    omega
  rw [hlenSpec] at hroom
  have hcountLe : n ≤ (methods.val.flatMap methodSpec).length := by
    have := flatMap_length_ge methods.val methodSpec (fun m => methodSpec_length_pos m)
    simpa [n] using this
  have roomM : out.val.length + 1 + 21 < UScalarTy.Usize.size := by omega
  obtain ⟨out1, hpushM, hout1⟩ := push_exact out (⟨77, by decide⟩ : Std.U8) (by omega)
  have hout1len : out1.val.length = out.val.length + 1 := by
    rw [hout1, List.length_append, List.length_singleton]
  have hdecRoom : out1.val.length + (decBytes n).length < UScalarTy.Usize.size := by
    rw [hout1len]; omega
  have hbudget : (Slice.len methods).val + 21 ≤ UScalarTy.Usize.size := by
    show n + 21 ≤ UScalarTy.Usize.size
    omega
  obtain ⟨out2, hpushDec, hout2⟩ :=
    push_usize_dec_exact out1 (Slice.len methods) (by simpa using hbudget)
      (by simpa [Slice.len, n] using hdecRoom)
  have hout2' : out2.val = out1.val ++ decBytes n := by
    simpa [Slice.len, n] using hout2
  have hout2len : out2.val.length = out1.val.length + (decBytes n).length := by
    rw [hout2', List.length_append]
  have roomOpen : out2.val.length + 1 + 21 < UScalarTy.Usize.size := by
    rw [hout2len, hout1len]; omega
  obtain ⟨out3, hpushOpen, hout3⟩ :=
    push_exact out2 (⟨91, by decide⟩ : Std.U8) (by omega)
  have hout3len : out3.val.length = out2.val.length + 1 := by
    rw [hout3, List.length_append, List.length_singleton]
  have roomLoop : out3.val.length + (methods.val.flatMap methodSpec).length + 21 <
      UScalarTy.Usize.size := by
    rw [hout3len, hout2len, hout1len]; omega
  obtain ⟨out4, hloop, hout4⟩ :=
    push_etag_methods_loop_exact out3 methods (by simpa using roomLoop)
  have hout4len : out4.val.length =
      out3.val.length + (methods.val.flatMap methodSpec).length := by
    rw [hout4, List.length_append]
  have roomClose : out4.val.length + 1 < UScalarTy.Usize.size := by
    rw [hout4len, hout3len, hout2len, hout1len]; omega
  obtain ⟨out5, hpushClose, hout5⟩ :=
    push_exact out4 (⟨93, by decide⟩ : Std.U8) roomClose
  have hloop' : descriptor.push_etag_methods_loop out3 methods
      (⟨0, by decide⟩ : Std.Usize) = Result.ok out4 := hloop
  have hexec : descriptor.push_etag_methods out methods = Result.ok out5 := by
    simp only [descriptor.push_etag_methods, bind_ok, hpushM, hpushDec, hpushOpen, hloop',
      hpushClose]
  refine ⟨out5, hexec, ?_⟩
  simp only [methodsSpec, tag, hout5, hout4, hout3, hout2', hout1, List.append_assoc]
  rfl

private theorem keySpec_length_pos (key : descriptor.Key) : 1 ≤ (keySpec key).length := by
  unfold keySpec
  have h := permissionSpec_length_pos key.permission
  simp only [List.length_append]
  omega

private theorem push_etag_keys_loop_exact (out : alloc.vec.Vec Std.U8)
    (keys : Slice descriptor.Key)
    (hroom : out.val.length + (keys.val.flatMap keySpec).length + 21 <
      UScalarTy.Usize.size) :
    ∃ out', descriptor.push_etag_keys_loop out keys (⟨0, by decide⟩ : Std.Usize) =
        .ok out' ∧
      out'.val = out.val ++ keys.val.flatMap keySpec := by
  let step := keySpec
  let loopBody := fun state : alloc.vec.Vec Std.U8 × Std.Usize =>
    descriptor.push_etag_keys_loop.body keys state.1 state.2
  have hdone : ∀ (out0 : alloc.vec.Vec Std.U8) (i : Std.Usize),
      i.val = keys.val.length → loopBody (out0, i) = Result.ok (ControlFlow.done out0) := by
    intro out0 i hi
    have hnot : ¬ i < Slice.len keys := by
      change ¬ i.val < keys.val.length; omega
    simp [loopBody, descriptor.push_etag_keys_loop.body, hnot]
  have hstep : ∀ (x : descriptor.Key) (rest : List descriptor.Key) (i : Std.Usize)
      (out0 : alloc.vec.Vec Std.U8),
      i.val < keys.val.length → keys.val.drop i.val = x :: rest →
      out0.val.length + (step x).length + 21 < UScalarTy.Usize.size →
      ∃ out0' : alloc.vec.Vec Std.U8, ∃ j : Std.Usize,
        j.val = i.val + 1 ∧ loopBody (out0, i) = Result.ok (ControlFlow.cont (out0', j)) ∧
        out0'.val = out0.val ++ step x := by
    intro x rest i out0 hi hdrop hroomStep
    have hcond : i < Slice.len keys := hi
    have hhead := drop_head_eq hi hdrop
    have hidx : Slice.index_usize keys i = Result.ok x := by
      apply Slice.index_usize_eq_ok_iff.mpr
      exact ⟨hi, hhead.1⟩
    have hfitNext : i.val + 1 < UScalarTy.Usize.size := by
      have := keys.bound; omega
    let j : Std.Usize := ⟨i.val + 1, hfitNext⟩
    have hnext : i + (⟨1, by decide⟩ : Std.Usize) = Result.ok j :=
      UScalar.add_of_lt i (⟨1, by decide⟩ : Std.Usize) hfitNext
    have hroomKey : out0.val.length + (keySpec x).length + 21 <
        UScalarTy.Usize.size := by simpa [step] using hroomStep
    have hlenKey : (keySpec x).length =
        (permissionSpec x.permission).length + (patternsSpec x.patterns).length := by
      simp [keySpec, List.length_append]
    rw [hlenKey] at hroomKey
    obtain ⟨o1, hperm, ho1⟩ :=
      push_etag_permission_exact out0 x.permission (by omega)
    have ho1len : o1.val.length = out0.val.length + (permissionSpec x.permission).length := by
      rw [ho1, List.length_append]
    obtain ⟨o2, hpat, ho2⟩ :=
      push_etag_patterns_exact o1 x.patterns (by rw [ho1len]; omega)
    have hbody : loopBody (out0, i) = Result.ok (ControlFlow.cont (o2, j)) := by
      simp only [loopBody, descriptor.push_etag_keys_loop.body, hcond, ite_true, bind_ok,
        hidx, hperm, hpat, hnext, alloc.vec.Vec.deref_eq]
    refine ⟨o2, j, rfl, hbody, ?_⟩
    simp only [step, keySpec, ho2, ho1, List.append_assoc]
  obtain ⟨out', hloop, hout⟩ :=
    indexed_loop_exact_loop keys loopBody step hdone hstep out
      (by simpa [loopBody, step] using hroom)
  refine ⟨out', ?_, hout⟩
  change loop loopBody (out, (⟨0, by decide⟩ : Std.Usize)) = Result.ok out'
  exact hloop

theorem push_etag_keys_exact (out : alloc.vec.Vec Std.U8) (keys : Slice descriptor.Key)
    (hroom : out.val.length + (keysSpec keys).length + 21 < UScalarTy.Usize.size) :
    ∃ out', descriptor.push_etag_keys out keys = .ok out' ∧
      out'.val = out.val ++ keysSpec keys := by
  let n := keys.val.length
  have hlenSpec : (keysSpec keys).length =
      1 + (decBytes n).length + 1 + (keys.val.flatMap keySpec).length + 1 := by
    simp [keysSpec, n, tag, List.length_append]
    omega
  rw [hlenSpec] at hroom
  have hcountLe : n ≤ (keys.val.flatMap keySpec).length := by
    have := flatMap_length_ge keys.val keySpec (fun k => keySpec_length_pos k)
    simpa [n] using this
  obtain ⟨out1, hpushK, hout1⟩ := push_exact out (⟨75, by decide⟩ : Std.U8) (by omega)
  have hout1len : out1.val.length = out.val.length + 1 := by
    rw [hout1, List.length_append, List.length_singleton]
  have hdecRoom : out1.val.length + (decBytes n).length < UScalarTy.Usize.size := by
    rw [hout1len]; omega
  have hbudget : (Slice.len keys).val + 21 ≤ UScalarTy.Usize.size := by
    show n + 21 ≤ UScalarTy.Usize.size
    omega
  obtain ⟨out2, hpushDec, hout2⟩ :=
    push_usize_dec_exact out1 (Slice.len keys) (by simpa using hbudget)
      (by simpa [Slice.len, n] using hdecRoom)
  have hout2' : out2.val = out1.val ++ decBytes n := by
    simpa [Slice.len, n] using hout2
  have hout2len : out2.val.length = out1.val.length + (decBytes n).length := by
    rw [hout2', List.length_append]
  obtain ⟨out3, hpushOpen, hout3⟩ :=
    push_exact out2 (⟨91, by decide⟩ : Std.U8) (by rw [hout2len, hout1len]; omega)
  have hout3len : out3.val.length = out2.val.length + 1 := by
    rw [hout3, List.length_append, List.length_singleton]
  have roomLoop : out3.val.length + (keys.val.flatMap keySpec).length + 21 <
      UScalarTy.Usize.size := by
    rw [hout3len, hout2len, hout1len]; omega
  obtain ⟨out4, hloop, hout4⟩ := push_etag_keys_loop_exact out3 keys (by simpa using roomLoop)
  have hout4len : out4.val.length = out3.val.length + (keys.val.flatMap keySpec).length := by
    rw [hout4, List.length_append]
  have roomClose : out4.val.length + 1 < UScalarTy.Usize.size := by
    rw [hout4len, hout3len, hout2len, hout1len]; omega
  obtain ⟨out5, hpushClose, hout5⟩ :=
    push_exact out4 (⟨93, by decide⟩ : Std.U8) roomClose
  have hloop' : descriptor.push_etag_keys_loop out3 keys (⟨0, by decide⟩ : Std.Usize) =
      Result.ok out4 := hloop
  have hexec : descriptor.push_etag_keys out keys = Result.ok out5 := by
    simp only [descriptor.push_etag_keys, bind_ok, hpushK, hpushDec, hpushOpen, hloop',
      hpushClose]
  refine ⟨out5, hexec, ?_⟩
  simp only [keysSpec, tag, hout5, hout4, hout3, hout2', hout1, List.append_assoc]
  rfl

private theorem resourceSpec_length_eq (r : descriptor.Resource) :
    (resourceSpec r).length =
      (lenPrefixed r.resource_type.val).length + (lenPrefixed r.plural.val).length +
      (lenPrefixed r.message.val).length + (lenPrefixed r.service.val).length +
      (lenPrefixed r.noun.val).length + (lenPrefixed r.name_field.val).length +
      (patternsSpec r.patterns).length := by
  simp [resourceSpec, List.length_append]
  omega

private theorem resourceSpec_length_pos (r : descriptor.Resource) :
    1 ≤ (resourceSpec r).length := by
  unfold resourceSpec
  have h := lenPrefixed_length_pos r.resource_type.val
  simp only [List.length_append]
  omega

private theorem push_etag_resources_loop_exact (out : alloc.vec.Vec Std.U8)
    (resources : Slice descriptor.Resource)
    (hroom : out.val.length + (resources.val.flatMap resourceSpec).length + 21 <
      UScalarTy.Usize.size) :
    ∃ out', descriptor.push_etag_resources_loop out resources (⟨0, by decide⟩ : Std.Usize) =
        .ok out' ∧
      out'.val = out.val ++ resources.val.flatMap resourceSpec := by
  let step := resourceSpec
  let loopBody := fun state : alloc.vec.Vec Std.U8 × Std.Usize =>
    descriptor.push_etag_resources_loop.body resources state.1 state.2
  have hdone : ∀ (out0 : alloc.vec.Vec Std.U8) (i : Std.Usize),
      i.val = resources.val.length → loopBody (out0, i) = Result.ok (ControlFlow.done out0) := by
    intro out0 i hi
    have hnot : ¬ i < Slice.len resources := by
      change ¬ i.val < resources.val.length; omega
    simp [loopBody, descriptor.push_etag_resources_loop.body, hnot]
  have hstep : ∀ (x : descriptor.Resource) (rest : List descriptor.Resource) (i : Std.Usize)
      (out0 : alloc.vec.Vec Std.U8),
      i.val < resources.val.length → resources.val.drop i.val = x :: rest →
      out0.val.length + (step x).length + 21 < UScalarTy.Usize.size →
      ∃ out0' : alloc.vec.Vec Std.U8, ∃ j : Std.Usize,
        j.val = i.val + 1 ∧ loopBody (out0, i) = Result.ok (ControlFlow.cont (out0', j)) ∧
        out0'.val = out0.val ++ step x := by
    intro x rest i out0 hi hdrop hroomStep
    have hcond : i < Slice.len resources := hi
    have hhead := drop_head_eq hi hdrop
    have hidx : Slice.index_usize resources i = Result.ok x := by
      apply Slice.index_usize_eq_ok_iff.mpr
      exact ⟨hi, hhead.1⟩
    have hfitNext : i.val + 1 < UScalarTy.Usize.size := by
      have := resources.bound; omega
    let j : Std.Usize := ⟨i.val + 1, hfitNext⟩
    have hnext : i + (⟨1, by decide⟩ : Std.Usize) = Result.ok j :=
      UScalar.add_of_lt i (⟨1, by decide⟩ : Std.Usize) hfitNext
    have hroomR : out0.val.length + (resourceSpec x).length + 21 <
        UScalarTy.Usize.size := by simpa [step] using hroomStep
    rw [resourceSpec_length_eq] at hroomR
    have hab1 : name.Text.as_bytes x.resource_type = Result.ok x.resource_type := rfl
    obtain ⟨r1, h1, hr1⟩ := push_len_prefixed_exact out0 x.resource_type (by omega)
    have hr1len : r1.val.length = out0.val.length + (lenPrefixed x.resource_type.val).length := by
      rw [hr1, List.length_append]
    have hab2 : name.Text.as_bytes x.plural = Result.ok x.plural := rfl
    obtain ⟨r2, h2, hr2⟩ :=
      push_len_prefixed_exact r1 x.plural (by rw [hr1len]; omega)
    have hr2len : r2.val.length = r1.val.length + (lenPrefixed x.plural.val).length := by
      rw [hr2, List.length_append]
    have hab3 : name.Text.as_bytes x.message = Result.ok x.message := rfl
    obtain ⟨r3, h3, hr3⟩ :=
      push_len_prefixed_exact r2 x.message (by rw [hr2len, hr1len]; omega)
    have hr3len : r3.val.length = r2.val.length + (lenPrefixed x.message.val).length := by
      rw [hr3, List.length_append]
    have hab4 : name.Text.as_bytes x.service = Result.ok x.service := rfl
    obtain ⟨r4, h4, hr4⟩ :=
      push_len_prefixed_exact r3 x.service (by rw [hr3len, hr2len, hr1len]; omega)
    have hr4len : r4.val.length = r3.val.length + (lenPrefixed x.service.val).length := by
      rw [hr4, List.length_append]
    have hab5 : name.Text.as_bytes x.noun = Result.ok x.noun := rfl
    obtain ⟨r5, h5, hr5⟩ :=
      push_len_prefixed_exact r4 x.noun (by rw [hr4len, hr3len, hr2len, hr1len]; omega)
    have hr5len : r5.val.length = r4.val.length + (lenPrefixed x.noun.val).length := by
      rw [hr5, List.length_append]
    have hab6 : name.Text.as_bytes x.name_field = Result.ok x.name_field := rfl
    obtain ⟨r6, h6, hr6⟩ :=
      push_len_prefixed_exact r5 x.name_field
        (by rw [hr5len, hr4len, hr3len, hr2len, hr1len]; omega)
    have hr6len : r6.val.length = r5.val.length + (lenPrefixed x.name_field.val).length := by
      rw [hr6, List.length_append]
    obtain ⟨r7, h7, hr7⟩ :=
      push_etag_patterns_exact r6 x.patterns
        (by rw [hr6len, hr5len, hr4len, hr3len, hr2len, hr1len]; omega)
    have hbody : loopBody (out0, i) = Result.ok (ControlFlow.cont (r7, j)) := by
      simp only [loopBody, descriptor.push_etag_resources_loop.body, hcond, ite_true, bind_ok,
        hidx, hab1, h1, hab2, h2, hab3, h3, hab4, h4, hab5, h5, hab6, h6, h7, hnext,
        alloc.vec.Vec.deref_eq]
    refine ⟨r7, j, rfl, hbody, ?_⟩
    simp only [step, resourceSpec, hr7, hr6, hr5, hr4, hr3, hr2, hr1, List.append_assoc]
  obtain ⟨out', hloop, hout⟩ :=
    indexed_loop_exact_loop resources loopBody step hdone hstep out
      (by simpa [loopBody, step] using hroom)
  refine ⟨out', ?_, hout⟩
  change loop loopBody (out, (⟨0, by decide⟩ : Std.Usize)) = Result.ok out'
  exact hloop

theorem push_etag_resources_exact (out : alloc.vec.Vec Std.U8)
    (resources : Slice descriptor.Resource)
    (hroom : out.val.length + (resourcesSpec resources).length + 21 <
      UScalarTy.Usize.size) :
    ∃ out', descriptor.push_etag_resources out resources = .ok out' ∧
      out'.val = out.val ++ resourcesSpec resources := by
  let n := resources.val.length
  have hlenSpec : (resourcesSpec resources).length =
      1 + (decBytes n).length + 1 + (resources.val.flatMap resourceSpec).length + 1 := by
    simp [resourcesSpec, n, tag, List.length_append]
    omega
  rw [hlenSpec] at hroom
  have hcountLe : n ≤ (resources.val.flatMap resourceSpec).length := by
    have := flatMap_length_ge resources.val resourceSpec
      (fun r => resourceSpec_length_pos r)
    simpa [n] using this
  obtain ⟨out1, hpushR, hout1⟩ :=
    push_exact out (⟨82, by decide⟩ : Std.U8) (by omega)
  have hout1len : out1.val.length = out.val.length + 1 := by
    rw [hout1, List.length_append, List.length_singleton]
  have hdecRoom : out1.val.length + (decBytes n).length < UScalarTy.Usize.size := by
    rw [hout1len]; omega
  have hbudget : (Slice.len resources).val + 21 ≤ UScalarTy.Usize.size := by
    show n + 21 ≤ UScalarTy.Usize.size
    omega
  obtain ⟨out2, hpushDec, hout2⟩ :=
    push_usize_dec_exact out1 (Slice.len resources) (by simpa using hbudget)
      (by simpa [Slice.len, n] using hdecRoom)
  have hout2' : out2.val = out1.val ++ decBytes n := by
    simpa [Slice.len, n] using hout2
  have hout2len : out2.val.length = out1.val.length + (decBytes n).length := by
    rw [hout2', List.length_append]
  obtain ⟨out3, hpushOpen, hout3⟩ :=
    push_exact out2 (⟨91, by decide⟩ : Std.U8) (by rw [hout2len, hout1len]; omega)
  have hout3len : out3.val.length = out2.val.length + 1 := by
    rw [hout3, List.length_append, List.length_singleton]
  have roomLoop : out3.val.length + (resources.val.flatMap resourceSpec).length + 21 <
      UScalarTy.Usize.size := by
    rw [hout3len, hout2len, hout1len]; omega
  obtain ⟨out4, hloop, hout4⟩ :=
    push_etag_resources_loop_exact out3 resources (by simpa using roomLoop)
  have hout4len : out4.val.length =
      out3.val.length + (resources.val.flatMap resourceSpec).length := by
    rw [hout4, List.length_append]
  have roomClose : out4.val.length + 1 < UScalarTy.Usize.size := by
    rw [hout4len, hout3len, hout2len, hout1len]; omega
  obtain ⟨out5, hpushClose, hout5⟩ :=
    push_exact out4 (⟨93, by decide⟩ : Std.U8) roomClose
  have hloop' : descriptor.push_etag_resources_loop out3 resources
      (⟨0, by decide⟩ : Std.Usize) = Result.ok out4 := hloop
  have hexec : descriptor.push_etag_resources out resources = Result.ok out5 := by
    simp only [descriptor.push_etag_resources, bind_ok, hpushR, hpushDec, hpushOpen,
      hloop', hpushClose]
  refine ⟨out5, hexec, ?_⟩
  simp only [resourcesSpec, tag, hout5, hout4, hout3, hout2', hout1, List.append_assoc]
  rfl

private theorem nbyte_val_self (b : Std.U8) : nbyte b.val = b := by
  apply UScalar.val_inj
  have hb : b.val < 256 := by
    have := b.bound
    change b.val < UScalarTy.U8.size at this
    rw [show UScalarTy.U8.size = 256 from rfl] at this
    exact this
  simp [nbyte, Nat.mod_eq_of_lt hb]

def escapeByteSpec (b : Std.U8) : List Std.U8 :=
  (escapeByteNat b.val).map nbyte

private theorem escapeBytes_eq (bytes : List Std.U8) :
    escapeBytes bytes = tag 34 ++ bytes.flatMap escapeByteSpec ++ tag 34 := rfl

private theorem escapeByteSpec_print {b : Std.U8}
    (hp : 33 ≤ b.val ∧ b.val ≤ 126 ∧ b.val ≠ 34 ∧ b.val ≠ 37) :
    escapeByteSpec b = [b] := by
  unfold escapeByteSpec escapeByteNat
  rw [ite_eq_left hp]
  simp [nbyte_val_self b]

private theorem escapeByteSpec_hex {b : Std.U8}
    (hn : ¬ (33 ≤ b.val ∧ b.val ≤ 126 ∧ b.val ≠ 34 ∧ b.val ≠ 37)) :
    escapeByteSpec b =
      [nbyte 37, nbyte (hexDigitNat (b.val / 16)), nbyte (hexDigitNat (b.val % 16))] := by
  unfold escapeByteSpec escapeByteNat
  rw [ite_eq_right hn]
  rfl

private theorem hex_digit_exact (value : Std.U8) (h : value.val < 16) :
    descriptor.hex_digit value = Result.ok (nbyte (hexDigitNat value.val)) := by
  by_cases hv : value.val < 10
  · have hval : (nbyte (hexDigitNat value.val)).val = 48 + value.val := by
      have hlt : 48 + value.val < 256 := by omega
      simp [hexDigitNat, hv, nbyte, Nat.mod_eq_of_lt hlt]
    have hsum : (⟨48, by decide⟩ : Std.U8) + value =
        Result.ok (nbyte (hexDigitNat value.val)) :=
      UScalar.add_eq_ok_iff.mpr hval
    have hcond : value < (⟨10, by decide⟩ : Std.U8) := by
      change value.val < 10; exact hv
    have hbody : descriptor.hex_digit value =
        (⟨48, by decide⟩ : Std.U8) + value := by
      unfold descriptor.hex_digit
      rw [ite_eq_left hcond]
    rw [hbody]; exact hsum
  · have hge : 10 ≤ value.val := by omega
    let shifted : Std.U8 :=
      ⟨value.val - 10, Nat.lt_of_le_of_lt (Nat.sub_le _ _) value.bound⟩
    have hsub : value - (⟨10, by decide⟩ : Std.U8) = Result.ok shifted :=
      UScalar.sub_of_le value (⟨10, by decide⟩ : Std.U8) (by change 10 ≤ value.val; omega)
    have hsumVal : (nbyte (hexDigitNat value.val)).val = 97 + shifted.val := by
      have hlt : 97 + (value.val - 10) < 256 := by omega
      have hfn : hexDigitNat value.val = 97 + (value.val - 10) := by
        unfold hexDigitNat
        rw [ite_eq_right (show ¬ value.val < 10 by omega)]
      change (nbyte (hexDigitNat value.val)).val = 97 + (value.val - 10)
      rw [hfn]
      simp [nbyte, Nat.mod_eq_of_lt hlt]
    have hsum : (⟨97, by decide⟩ : Std.U8) + shifted =
        Result.ok (nbyte (hexDigitNat value.val)) :=
      UScalar.add_eq_ok_iff.mpr hsumVal
    have hnot : ¬ value < (⟨10, by decide⟩ : Std.U8) := by
      change ¬ value.val < 10; omega
    have hbody : descriptor.hex_digit value =
        ((value - (⟨10, by decide⟩ : Std.U8)) >>= fun i =>
          (⟨97, by decide⟩ : Std.U8) + i) := by
      unfold descriptor.hex_digit
      rw [ite_eq_right hnot]
    rw [hbody, hsub]
    simp only [bind_ok]
    exact hsum

private theorem div16_bound (b : Std.U8) : b.val / 16 < 16 := by
  have hb : b.val < 256 := by
    have := b.bound
    change b.val < UScalarTy.U8.size at this
    rw [show UScalarTy.U8.size = 256 from rfl] at this
    exact this
  exact Nat.div_lt_of_lt_mul (by omega : b.val < 16 * 16)

private def escapeHexCode (out : alloc.vec.Vec Std.U8) (b : Std.U8) :
    Result (alloc.vec.Vec Std.U8) := do
  let out1 ← alloc.vec.Vec.push out (⟨37, by decide⟩ : Std.U8)
  let i2 ← b / (⟨16, by decide⟩ : Std.U8)
  let i3 ← descriptor.hex_digit i2
  let out2 ← alloc.vec.Vec.push out1 i3
  let i4 ← b % (⟨16, by decide⟩ : Std.U8)
  let i5 ← descriptor.hex_digit i4
  alloc.vec.Vec.push out2 i5

private theorem escapeHexCode_exact (out : alloc.vec.Vec Std.U8) (b : Std.U8)
    (hn : ¬ (33 ≤ b.val ∧ b.val ≤ 126 ∧ b.val ≠ 34 ∧ b.val ≠ 37))
    (hroom : out.val.length + (escapeByteSpec b).length + 21 < UScalarTy.Usize.size) :
    ∃ out1, escapeHexCode out b = Result.ok out1 ∧
      out1.val = out.val ++ escapeByteSpec b := by
  have hspec : (escapeByteSpec b).length = 3 := by
    rw [escapeByteSpec_hex hn]
    rfl
  rw [hspec] at hroom
  obtain ⟨o1, hpush37, ho1⟩ :=
    push_exact out (⟨37, by decide⟩ : Std.U8) (by omega)
  have ho1len : o1.val.length = out.val.length + 1 := by
    rw [ho1, List.length_append, List.length_singleton]
  let hi : Std.U8 :=
    ⟨b.val / 16, Nat.lt_of_le_of_lt (Nat.div_le_self _ _) b.bound⟩
  have hdiv : b / (⟨16, by decide⟩ : Std.U8) = Result.ok hi :=
    UScalar.div_of_ne_zero b (⟨16, by decide⟩ : Std.U8) (by decide)
  have hhexHi := hex_digit_exact hi (by change b.val / 16 < 16; exact div16_bound b)
  obtain ⟨o2, hpushHi0, ho2⟩ :=
    push_exact o1 (nbyte (hexDigitNat (b.val / 16))) (by rw [ho1len]; omega)
  have hpushHi : o1.push (nbyte (hexDigitNat hi.val)) = Result.ok o2 := hpushHi0
  have ho2len : o2.val.length = o1.val.length + 1 := by
    rw [ho2, List.length_append, List.length_singleton]
  let lo : Std.U8 :=
    ⟨b.val % 16, by
      have hb : b.val < 256 := by
        have := b.bound
        change b.val < UScalarTy.U8.size at this
        rw [show UScalarTy.U8.size = 256 from rfl] at this
        exact this
      have hmod := Nat.mod_lt b.val (by decide : 0 < 16)
      change b.val % 16 < UScalarTy.U8.size
      rw [show UScalarTy.U8.size = 256 from rfl]
      omega⟩
  have hmod : b % (⟨16, by decide⟩ : Std.U8) = Result.ok lo :=
    UScalar.mod_of_ne_zero b (⟨16, by decide⟩ : Std.U8) (by decide)
  have hhexLo := hex_digit_exact lo (by change b.val % 16 < 16; exact Nat.mod_lt _ (by decide))
  obtain ⟨o3, hpushLo0, ho3⟩ :=
    push_exact o2 (nbyte (hexDigitNat (b.val % 16))) (by rw [ho2len, ho1len]; omega)
  have hpushLo : o2.push (nbyte (hexDigitNat lo.val)) = Result.ok o3 := hpushLo0
  have hexec : escapeHexCode out b = Result.ok o3 := by
    simp only [escapeHexCode, bind_ok, hpush37, hdiv, hhexHi, hpushHi, hmod, hhexLo, hpushLo]
  refine ⟨o3, hexec, ?_⟩
  simp only [ho3, ho2, ho1, escapeByteSpec_hex hn, List.append_assoc]
  rfl

def printableByte (v : Nat) : Bool :=
  decide (33 ≤ v ∧ v ≤ 126 ∧ v ≠ 34 ∧ v ≠ 37)

private theorem printableByte_true {v : Nat} :
    printableByte v = true ↔ 33 ≤ v ∧ v ≤ 126 ∧ v ≠ 34 ∧ v ≠ 37 := by
  simp [printableByte, decide_eq_true_eq]

private def quoted_escape_cont {β : Type} (out : alloc.vec.Vec Std.U8) (b : Std.U8)
    (k : alloc.vec.Vec Std.U8 → Result β) : Result β :=
  if b >= (⟨33, by decide⟩ : Std.U8) then
    if b <= (⟨126, by decide⟩ : Std.U8) then
      if b != (⟨34, by decide⟩ : Std.U8) then
        if b != (⟨37, by decide⟩ : Std.U8) then
          (alloc.vec.Vec.push out b >>= k)
        else escapeHexCode out b >>= k
      else escapeHexCode out b >>= k
    else escapeHexCode out b >>= k
  else escapeHexCode out b >>= k

private theorem quoted_escape_cont_eq {β : Type} (out : alloc.vec.Vec Std.U8) (b : Std.U8)
    (k : alloc.vec.Vec Std.U8 → Result β) :
    quoted_escape_cont out b k =
      ((if printableByte b.val then alloc.vec.Vec.push out b else escapeHexCode out b) >>= k) := by
  by_cases hp : printableByte b.val = true
  · have hp' := printableByte_true.mp hp
    have h33 : b ≥ (⟨33, by decide⟩ : Std.U8) := by
      change 33 ≤ b.val; exact hp'.1
    have h126 : b ≤ (⟨126, by decide⟩ : Std.U8) := by
      change b.val ≤ 126; exact hp'.2.1
    have h34 : (b != (⟨34, by decide⟩ : Std.U8)) = true := by
      apply bne_iff_ne.mpr
      intro hb
      exact hp'.2.2.1 (by have := congrArg UScalar.val hb; exact this)
    have h37 : (b != (⟨37, by decide⟩ : Std.U8)) = true := by
      apply bne_iff_ne.mpr
      intro hb
      exact hp'.2.2.2 (by have := congrArg UScalar.val hb; exact this)
    simp only [quoted_escape_cont, hp, ite_true, h33, h126, h34, h37]
  · have hpFalse : printableByte b.val = false := by
      cases h : printableByte b.val <;> simp_all
    simp only [hpFalse, quoted_escape_cont, Bool.false_eq_true, ite_false]
    by_cases h1 : b ≥ (⟨33, by decide⟩ : Std.U8)
    · by_cases h2 : b ≤ (⟨126, by decide⟩ : Std.U8)
      · by_cases h3 : (b != (⟨34, by decide⟩ : Std.U8)) = true
        · by_cases h4 : (b != (⟨37, by decide⟩ : Std.U8)) = true
          · exfalso
            apply hp
            rw [printableByte_true]
            refine ⟨?_, ?_, ?_, ?_⟩
            · change 33 ≤ b.val at h1; exact h1
            · change b.val ≤ 126 at h2; exact h2
            · intro hv
              exact (bne_iff_ne.mp h3) (UScalar.val_inj hv)
            · intro hv
              exact (bne_iff_ne.mp h4) (UScalar.val_inj hv)
          · simp only [ite_eq_left h1, ite_eq_left h2, ite_eq_left h3, ite_eq_right h4]
        · simp only [ite_eq_left h1, ite_eq_left h2, ite_eq_right h3]
      · simp only [ite_eq_left h1, ite_eq_right h2]
    · simp only [ite_eq_right h1]

private theorem quoted_etag_loop_body_eq_cont (canonical : Slice Std.U8)
    (out : alloc.vec.Vec Std.U8) (i : Std.Usize) :
    descriptor.quoted_etag_loop.body canonical out i =
      (do
        let i1 := Slice.len canonical
        if i < i1 then
          let b ← Slice.index_usize canonical i
          quoted_escape_cont out b (fun o =>
            (do let i2 ← i + (⟨1, by decide⟩ : Std.Usize)
                Result.ok (ControlFlow.cont (o, i2))))
        else Result.ok (ControlFlow.done out)) := by
  simp only [descriptor.quoted_etag_loop.body, quoted_escape_cont, escapeHexCode, bind_assoc]

private theorem quoted_etag_loop_exact (canonical : Slice Std.U8)
    (out : alloc.vec.Vec Std.U8)
    (hroom : out.val.length + (canonical.val.flatMap escapeByteSpec).length + 21 <
      UScalarTy.Usize.size) :
    ∃ out', descriptor.quoted_etag_loop canonical out (⟨0, by decide⟩ : Std.Usize) =
        .ok out' ∧
      out'.val = out.val ++ canonical.val.flatMap escapeByteSpec := by
  let step := escapeByteSpec
  let loopBody := fun state : alloc.vec.Vec Std.U8 × Std.Usize =>
    descriptor.quoted_etag_loop.body canonical state.1 state.2
  have hdone : ∀ (out0 : alloc.vec.Vec Std.U8) (i : Std.Usize),
      i.val = canonical.val.length → loopBody (out0, i) = Result.ok (ControlFlow.done out0) := by
    intro out0 i hi
    have hnot : ¬ i < Slice.len canonical := by
      change ¬ i.val < canonical.val.length; omega
    simp [loopBody, descriptor.quoted_etag_loop.body, hnot]
  have hstep : ∀ (x : Std.U8) (rest : List Std.U8) (i : Std.Usize)
      (out0 : alloc.vec.Vec Std.U8),
      i.val < canonical.val.length → canonical.val.drop i.val = x :: rest →
      out0.val.length + (step x).length + 21 < UScalarTy.Usize.size →
      ∃ out0' : alloc.vec.Vec Std.U8, ∃ j : Std.Usize,
        j.val = i.val + 1 ∧ loopBody (out0, i) = Result.ok (ControlFlow.cont (out0', j)) ∧
        out0'.val = out0.val ++ step x := by
    intro b rest i out0 hi hdrop hroomStep
    have hcond : i < Slice.len canonical := hi
    have hhead := drop_head_eq hi hdrop
    have hidx : Slice.index_usize canonical i = Result.ok b := by
      apply Slice.index_usize_eq_ok_iff.mpr
      exact ⟨hi, hhead.1⟩
    have hfitNext : i.val + 1 < UScalarTy.Usize.size := by
      have := canonical.bound; omega
    let j : Std.Usize := ⟨i.val + 1, hfitNext⟩
    have hnext : i + (⟨1, by decide⟩ : Std.Usize) = Result.ok j :=
      UScalar.add_of_lt i (⟨1, by decide⟩ : Std.Usize) hfitNext
    have hroomB : out0.val.length + (escapeByteSpec b).length + 21 <
        UScalarTy.Usize.size := by simpa [step] using hroomStep
    let k : alloc.vec.Vec Std.U8 →
        Result (ControlFlow (alloc.vec.Vec Std.U8 × Std.Usize) (alloc.vec.Vec Std.U8)) :=
      fun o => do
        let i2 ← i + (⟨1, by decide⟩ : Std.Usize)
        Result.ok (ControlFlow.cont (o, i2))
    have hk : ∀ o : alloc.vec.Vec Std.U8,
        k o = Result.ok (ControlFlow.cont (o, j)) := by
      intro o
      simp only [k, hnext, bind_ok]
    by_cases hp : printableByte b.val = true
    · have hp' := printableByte_true.mp hp
      have hspec : escapeByteSpec b = [b] := escapeByteSpec_print hp'
      have roomPush : out0.val.length + 1 + 21 < UScalarTy.Usize.size := by
        rw [hspec, List.length_singleton] at hroomB; omega
      obtain ⟨o, hpush, ho⟩ := push_exact out0 b (by omega)
      have hbody : loopBody (out0, i) = Result.ok (ControlFlow.cont (o, j)) := by
        simp only [loopBody, quoted_etag_loop_body_eq_cont, hcond, ite_true, bind_ok, hidx]
        change quoted_escape_cont out0 b k = Result.ok (ControlFlow.cont (o, j))
        rw [quoted_escape_cont_eq out0 b k]
        simp only [hp, ite_true]
        rw [hpush, bind_ok]
        exact hk o
      refine ⟨o, j, rfl, hbody, ?_⟩
      rw [ho]
      change out0.val ++ [b] = out0.val ++ escapeByteSpec b
      rw [hspec]
    · have hpFalse : printableByte b.val = false := by
        cases h : printableByte b.val <;> simp_all
      have hn : ¬ (33 ≤ b.val ∧ b.val ≤ 126 ∧ b.val ≠ 34 ∧ b.val ≠ 37) := by
        intro h
        exact hp (printableByte_true.mpr h)
      have hspec : escapeByteSpec b =
          [nbyte 37, nbyte (hexDigitNat (b.val / 16)),
            nbyte (hexDigitNat (b.val % 16))] := escapeByteSpec_hex hn
      have hspecLen : (escapeByteSpec b).length = 3 := by
        rw [hspec]; rfl
      have hroom3 : out0.val.length + 3 + 21 < UScalarTy.Usize.size := by
        rw [hspecLen] at hroomB; exact hroomB
      obtain ⟨o, hexec, ho⟩ := escapeHexCode_exact out0 b hn (by rw [hspecLen]; exact hroom3)
      have hbody : loopBody (out0, i) = Result.ok (ControlFlow.cont (o, j)) := by
        simp only [loopBody, quoted_etag_loop_body_eq_cont, hcond, ite_true, bind_ok, hidx]
        change quoted_escape_cont out0 b k = Result.ok (ControlFlow.cont (o, j))
        rw [quoted_escape_cont_eq out0 b k]
        simp only [hpFalse, Bool.false_eq_true, ite_false]
        rw [hexec, bind_ok]
        exact hk o
      refine ⟨o, j, rfl, hbody, ?_⟩
      simpa [step] using ho
  obtain ⟨out', hloop, hout⟩ :=
    indexed_loop_exact_loop canonical loopBody step hdone hstep out
      (by simpa [loopBody, step] using hroom)
  refine ⟨out', ?_, hout⟩
  change loop loopBody (out, (⟨0, by decide⟩ : Std.Usize)) = Result.ok out'
  exact hloop

private theorem hexDigitNat_lt_128 {v : Nat} (h : v < 16) : hexDigitNat v < 128 := by
  unfold hexDigitNat
  by_cases hv : v < 10 <;> simp [hv] <;> omega

private theorem nbyte_val_of_lt {n : Nat} (h : n < 256) : (nbyte n).val = n := by
  simp [nbyte, Nat.mod_eq_of_lt h]

private theorem escapeByteSpec_ascii (b : Std.U8) :
    ∀ x ∈ escapeByteSpec b, x.val < 128 := by
  intro x hx
  by_cases hp : printableByte b.val = true
  · have hp' := printableByte_true.mp hp
    have heq : escapeByteSpec b = [b] := escapeByteSpec_print hp'
    rw [heq] at hx
    simp only [List.mem_singleton] at hx
    subst x
    omega
  · have hpFalse : printableByte b.val = false := by
      cases h : printableByte b.val <;> simp_all
    have hn : ¬ (33 ≤ b.val ∧ b.val ≤ 126 ∧ b.val ≠ 34 ∧ b.val ≠ 37) := by
      intro h
      exact hp (printableByte_true.mpr h)
    have heq := escapeByteSpec_hex hn
    rw [heq] at hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    have hb : b.val < 256 := by
      have := b.bound
      change b.val < UScalarTy.U8.size at this
      rw [show UScalarTy.U8.size = 256 from rfl] at this
      exact this
    have hdiv : b.val / 16 < 16 := div16_bound b
    have hmod : b.val % 16 < 16 := Nat.mod_lt _ (by decide)
    rcases hx with rfl | hx
    · rw [nbyte_val_of_lt (by decide)]
      decide
    · rcases hx with rfl | rfl
      · have hsafe : hexDigitNat (b.val / 16) < 256 :=
          Nat.lt_trans (hexDigitNat_lt_128 hdiv) (by decide)
        rw [nbyte_val_of_lt hsafe]
        exact hexDigitNat_lt_128 hdiv
      · have hsafe : hexDigitNat (b.val % 16) < 256 :=
          Nat.lt_trans (hexDigitNat_lt_128 hmod) (by decide)
        rw [nbyte_val_of_lt hsafe]
        exact hexDigitNat_lt_128 hmod

private theorem escapeBytes_ascii (bytes : List Std.U8) :
    ∀ x ∈ escapeBytes bytes, x.val < 128 := by
  intro x hx
  have hx' : (x ∈ tag 34 ∨ x ∈ bytes.flatMap escapeByteSpec) ∨ x ∈ tag 34 := by
    simpa only [List.mem_append, List.mem_flatMap, List.mem_singleton, escapeBytes_eq]
      using hx
  rcases hx' with (hx | hx) | hx
  · simp only [tag, List.mem_singleton] at hx
    subst x
    simp [nbyte]
  · rw [List.mem_flatMap] at hx
    rcases hx with ⟨b, _, hb⟩
    exact escapeByteSpec_ascii b x hb
  · simp only [tag, List.mem_singleton] at hx
    subst x
    simp [nbyte]

theorem quoted_etag_exact (canonical : Slice Std.U8)
    (hroom : (escapeBytes canonical.val).length + 21 < UScalarTy.Usize.size) :
    ∃ out : name.Text, descriptor.quoted_etag canonical = .ok out ∧
      out.val = escapeBytes canonical.val := by
  have hsize : UScalarTy.Usize.size = 18446744073709551616 := rfl
  have hlenEsc : (escapeBytes canonical.val).length =
      1 + (canonical.val.flatMap escapeByteSpec).length + 1 := by
    rw [escapeBytes_eq]
    simp [tag, List.length_append]
    omega
  have roomFirst : (alloc.vec.Vec.new Std.U8).val.length + 1 + 21 <
      UScalarTy.Usize.size := by
    simp only [alloc.vec.Vec.new_val, List.length_nil]
    omega
  obtain ⟨out1, hpushFirst, hout1⟩ :=
    push_exact (alloc.vec.Vec.new Std.U8) (⟨34, by decide⟩ : Std.U8) (by omega)
  have hout1' : out1.val = [nbyte 34] := by
    have h34 : (⟨34, by decide⟩ : Std.U8) = nbyte 34 :=
      (nbyte_eq_of_lt (by decide)).symm
    rw [hout1, h34]
    simp [alloc.vec.Vec.new_val]
  have hout1len : out1.val.length = 1 := by rw [hout1']; rfl
  have roomLoop : out1.val.length + (canonical.val.flatMap escapeByteSpec).length + 21 <
      UScalarTy.Usize.size := by
    rw [hout1len]
    rw [hlenEsc] at hroom
    omega
  obtain ⟨out2, hloop, hout2⟩ :=
    quoted_etag_loop_exact canonical out1 (by simpa using roomLoop)
  have hout2len : out2.val.length = 1 + (canonical.val.flatMap escapeByteSpec).length := by
    rw [hout2, List.length_append, hout1len]
  have roomLast : out2.val.length + 1 < UScalarTy.Usize.size := by
    rw [hout2len]
    rw [hlenEsc] at hroom
    omega
  obtain ⟨out3, hpushLast, hout3⟩ :=
    push_exact out2 (⟨34, by decide⟩ : Std.U8) roomLast
  have hout3val : out3.val = escapeBytes canonical.val := by
    have h34 : (⟨34, by decide⟩ : Std.U8) = nbyte 34 :=
      (nbyte_eq_of_lt (by decide)).symm
    rw [hout3, h34, hout2, hout1', escapeBytes_eq]
    simp [tag]
  have hvalid : Utf8Valid out3.val := by
    apply Utf8Valid.of_ascii
    intro b hb
    rw [hout3val] at hb
    exact escapeBytes_ascii canonical.val b hb
  have hparse : name.Text.parse out3 = Result.ok (.Ok out3) :=
    AuthzProof.Utf8.parse_ok_iff out3 out3 |>.mpr ⟨hvalid, rfl⟩
  have hloop' : descriptor.quoted_etag_loop canonical out1 (⟨0, by decide⟩ : Std.Usize) =
      Result.ok out2 := hloop
  have hexec : descriptor.quoted_etag canonical = Result.ok out3 := by
    simp only [descriptor.quoted_etag, bind_ok, hpushFirst, hloop', hpushLast,
      alloc.vec.Vec.deref_eq, hparse]
  exact ⟨out3, hexec, hout3val⟩

private theorem escapeByteSpec_length_pos (b : Std.U8) : 1 ≤ (escapeByteSpec b).length := by
  by_cases hp : printableByte b.val = true
  · have h := escapeByteSpec_print (printableByte_true.mp hp)
    rw [h]; simp
  · have hn : ¬ (33 ≤ b.val ∧ b.val ≤ 126 ∧ b.val ≠ 34 ∧ b.val ≠ 37) := by
      intro h; exact hp (printableByte_true.mpr h)
    have h := escapeByteSpec_hex hn
    rw [h]; simp

theorem escapeBytes_length_ge (bytes : List Std.U8) :
    bytes.length ≤ (escapeBytes bytes).length := by
  have hflat := flatMap_length_ge bytes escapeByteSpec (fun b => escapeByteSpec_length_pos b)
  have hlen : (escapeBytes bytes).length =
      1 + (bytes.flatMap escapeByteSpec).length + 1 := by
    rw [escapeBytes_eq]
    simp [tag, List.length_append]
    omega
  omega

private def serviceCode (out : alloc.vec.Vec Std.U8) :
    Option name.Text → Result (alloc.vec.Vec Std.U8)
  | none => alloc.vec.Vec.push out (⟨45, by decide⟩ : Std.U8)
  | some service => do
      let out2 ← alloc.vec.Vec.push out (⟨83, by decide⟩ : Std.U8)
      let s ← name.Text.as_bytes service
      descriptor.push_len_prefixed out2 s

private theorem serviceCode_exact (out : alloc.vec.Vec Std.U8)
    (service : Option name.Text)
    (hroom : out.val.length + (serviceSpec service).length + 21 <
      UScalarTy.Usize.size) :
    ∃ out1, serviceCode out service = Result.ok out1 ∧
      out1.val = out.val ++ serviceSpec service := by
  cases service with
  | none =>
    have hlen : (serviceSpec none).length = 1 := rfl
    obtain ⟨out1, h, hval⟩ := push_exact out (⟨45, by decide⟩ : Std.U8)
      (by rw [hlen] at hroom; omega)
    exact ⟨out1, by simpa [serviceCode] using h,
      by simpa [serviceSpec, tag, nbyte] using hval⟩
  | some value =>
    have hlen : (serviceSpec (some value)).length =
        1 + (lenPrefixed value.val).length := by
      simp [serviceSpec, tag]; omega
    rw [hlen] at hroom
    obtain ⟨out1, hpush, hout1⟩ :=
      push_exact out (⟨83, by decide⟩ : Std.U8) (by omega)
    have hout1len : out1.val.length = out.val.length + 1 := by
      rw [hout1, List.length_append, List.length_singleton]
    have hab : name.Text.as_bytes value = Result.ok value := rfl
    obtain ⟨out2, hlp, hout2⟩ :=
      push_len_prefixed_exact out1 value (by rw [hout1len]; omega)
    refine ⟨out2, ?_, ?_⟩
    · simp only [serviceCode, bind_ok, hpush, hab, hlp]
    · simp only [serviceSpec, tag, hout2, hout1, List.append_assoc]
      rfl

private def catalogFromPrefix (self : descriptor.Catalog)
    (out : alloc.vec.Vec Std.U8) : Result name.Text := do
  let out1 ← serviceCode out self.service
  let s1 := alloc.vec.Vec.deref self.resources
  let out2 ← descriptor.push_etag_resources out1 s1
  let s2 := alloc.vec.Vec.deref self.keys
  let out3 ← descriptor.push_etag_keys out2 s2
  let s3 := alloc.vec.Vec.deref self.methods
  let out4 ← descriptor.push_etag_methods out3 s3
  let s4 := alloc.vec.Vec.deref out4
  descriptor.quoted_etag s4

private theorem etag_after_prefix_eq (self : descriptor.Catalog)
    (out : alloc.vec.Vec Std.U8) :
    (do
      let out1 ←
        match self.service with
        | none => alloc.vec.Vec.push out (⟨45, by decide⟩ : Std.U8)
        | some service => do
            let out2 ← alloc.vec.Vec.push out (⟨83, by decide⟩ : Std.U8)
            let s1 ← name.Text.as_bytes service
            descriptor.push_len_prefixed out2 s1
      let s1 := alloc.vec.Vec.deref self.resources
      let out2 ← descriptor.push_etag_resources out1 s1
      let s2 := alloc.vec.Vec.deref self.keys
      let out3 ← descriptor.push_etag_keys out2 s2
      let s3 := alloc.vec.Vec.deref self.methods
      let out4 ← descriptor.push_etag_methods out3 s3
      let s4 := alloc.vec.Vec.deref out4
      descriptor.quoted_etag s4) =
    catalogFromPrefix self out := by
  cases hserv : self.service <;>
    simp [serviceCode, catalogFromPrefix, hserv, bind_assoc] <;>
    rfl

theorem catalog_etag_exact (self : descriptor.Catalog)
    (hroom : (etagSpec self).length + 21 < UScalarTy.Usize.size) :
    ∃ out : name.Text, descriptor.Catalog.etag self = .ok out ∧
      out.val = etagSpec self := by
  let xs : List Std.U8 := [(⟨118, by decide⟩ : Std.U8), (⟨49, by decide⟩ : Std.U8)]
  let s : Slice Std.U8 := ⟨xs, by decide⟩
  have hs_eq : (Array.to_slice (Array.make (⟨2, by decide⟩ : Std.Usize)
      [ (⟨118, by decide⟩ : Std.U8), (⟨49, by decide⟩ : Std.U8) ])) = s := by
    apply Slice.val_inj
    exact AuthzProof.Primitives.array_make_to_slice (⟨2, by decide⟩ : Std.Usize)
      [ (⟨118, by decide⟩ : Std.U8), (⟨49, by decide⟩ : Std.U8) ] (by decide)
  have hlift : lift (Array.to_slice (Array.make (⟨2, by decide⟩ : Std.Usize)
      [ (⟨118, by decide⟩ : Std.U8), (⟨49, by decide⟩ : Std.U8) ])) = Result.ok s := by
    simp [lift, hs_eq]
  have hroomExt0 : (alloc.vec.Vec.new Std.U8).val.length + s.val.length <
      UScalarTy.Usize.size := by
    have hsize : UScalarTy.Usize.size = 18446744073709551616 := rfl
    simp [alloc.vec.Vec.new_val, s, xs]
    omega
  obtain ⟨out0, hpushExtend, hout0⟩ :=
    extend_exact (alloc.vec.Vec.new Std.U8) s hroomExt0
  have hout0val : out0.val = tag 118 ++ tag 49 := by
    rw [hout0]
    simp [alloc.vec.Vec.new_val, s, xs, tag, nbyte]
  have hout0len : out0.val.length = 2 := by
    rw [hout0val]
    decide
  have hcanonLen : (canonicalSpec self).length =
      1 + 1 + (serviceSpec self.service).length + (resourcesSpec self.resources).length +
      (keysSpec self.keys).length + (methodsSpec self.methods).length := by
    simp [canonicalSpec, tag, List.length_append]
    omega
  have hcanonRoom : (canonicalSpec self).length + 21 < UScalarTy.Usize.size := by
    have hge := escapeBytes_length_ge (canonicalSpec self)
    have hroomEsc : (escapeBytes (canonicalSpec self)).length + 21 < UScalarTy.Usize.size := by
      simpa [etagSpec] using hroom
    omega
  have roomService : out0.val.length + (serviceSpec self.service).length + 21 <
      UScalarTy.Usize.size := by
    rw [hout0len]; omega
  obtain ⟨out1, hservice, hout1⟩ :=
    serviceCode_exact out0 self.service (by simpa using roomService)
  have hout1len : out1.val.length = 2 + (serviceSpec self.service).length := by
    rw [hout1, List.length_append, hout0len]
  have roomResources : out1.val.length + (resourcesSpec self.resources).length + 21 <
      UScalarTy.Usize.size := by
    rw [hout1len]; omega
  obtain ⟨out2, hresources, hout2⟩ :=
    push_etag_resources_exact out1 self.resources (by simpa using roomResources)
  have hout2len : out2.val.length = out1.val.length +
      (resourcesSpec self.resources).length := by
    rw [hout2, List.length_append]
  have roomKeys : out2.val.length + (keysSpec self.keys).length + 21 <
      UScalarTy.Usize.size := by
    rw [hout2len]; omega
  obtain ⟨out3, hkeys, hout3⟩ :=
    push_etag_keys_exact out2 self.keys (by simpa using roomKeys)
  have hout3len : out3.val.length = out2.val.length + (keysSpec self.keys).length := by
    rw [hout3, List.length_append]
  have roomMethods : out3.val.length + (methodsSpec self.methods).length + 21 <
      UScalarTy.Usize.size := by
    rw [hout3len]; omega
  obtain ⟨out4, hmethods, hout4⟩ :=
    push_etag_methods_exact out3 self.methods (by simpa using roomMethods)
  have hout4val : out4.val = canonicalSpec self := by
    rw [hout4, hout3, hout2, hout1, hout0val]
    simp only [canonicalSpec, serviceSpec, tag, List.append_assoc]
  have hquotedRoom : (escapeBytes out4.val).length + 21 < UScalarTy.Usize.size := by
    rw [hout4val]
    exact hroom
  obtain ⟨final, hquoted, hfinal⟩ := quoted_etag_exact out4 hquotedRoom
  have hfrom : catalogFromPrefix self out0 = Result.ok final := by
    simp only [catalogFromPrefix, alloc.vec.Vec.deref_eq]
    rw [hservice, bind_ok, hresources, bind_ok, hkeys, bind_ok, hmethods, bind_ok, hquoted]
  have hprefix : descriptor.Catalog.etag self =
      (do
        let s ← lift (Array.to_slice (Array.make (⟨2, by decide⟩ : Std.Usize)
          [ (⟨118, by decide⟩ : Std.U8), (⟨49, by decide⟩ : Std.U8) ]))
        let out ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8
          (alloc.vec.Vec.new Std.U8) s
        let out1 ←
          match self.service with
          | none => alloc.vec.Vec.push out (⟨45, by decide⟩ : Std.U8)
          | some service => do
              let out2 ← alloc.vec.Vec.push out (⟨83, by decide⟩ : Std.U8)
              let s1 ← name.Text.as_bytes service
              descriptor.push_len_prefixed out2 s1
        let s1 := alloc.vec.Vec.deref self.resources
        let out2 ← descriptor.push_etag_resources out1 s1
        let s2 := alloc.vec.Vec.deref self.keys
        let out3 ← descriptor.push_etag_keys out2 s2
        let s3 := alloc.vec.Vec.deref self.methods
        let out4 ← descriptor.push_etag_methods out3 s3
        let s4 := alloc.vec.Vec.deref out4
        descriptor.quoted_etag s4) := by
    rfl
  have hexec : descriptor.Catalog.etag self = Result.ok final := by
    rw [hprefix]
    rw [hlift]
    rw [bind_ok]
    rw [hpushExtend]
    rw [bind_ok]
    rw [etag_after_prefix_eq self out0]
    exact hfrom
  refine ⟨final, hexec, ?_⟩
  rw [hfinal, hout4val]
  rfl

private theorem nbyte_inj_of_lt {a b : Nat} (ha : a < 256) (hb : b < 256)
    (h : nbyte a = nbyte b) : a = b := by
  have hv := congrArg UScalar.val h
  simp [nbyte, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at hv
  exact hv

private theorem hexDigitNat_inj {a b : Nat} (ha : a < 16) (hb : b < 16)
    (h : hexDigitNat a = hexDigitNat b) : a = b := by
  unfold hexDigitNat at h
  by_cases h10 : a < 10 <;> by_cases hb10 : b < 10 <;>
    simp [h10, hb10] at h <;> omega

private theorem escapeByteSpec_injective : Function.Injective escapeByteSpec := by
  intro a b h
  by_cases ha : printableByte a.val = true
  · have ha' := printableByte_true.mp ha
    have hca : escapeByteSpec a = [a] := escapeByteSpec_print ha'
    rw [hca] at h
    by_cases hb : printableByte b.val = true
    · have hcb : escapeByteSpec b = [b] := escapeByteSpec_print (printableByte_true.mp hb)
      rw [hcb] at h
      simpa using h
    · have hnb : ¬ (33 ≤ b.val ∧ b.val ≤ 126 ∧ b.val ≠ 34 ∧ b.val ≠ 37) := by
        intro hh; exact hb (printableByte_true.mpr hh)
      rw [escapeByteSpec_hex hnb] at h
      simp only [List.cons.injEq, List.nil_eq] at h
      obtain ⟨hfirst, _⟩ := h
      have aval := congrArg UScalar.val hfirst
      simp [nbyte] at aval
      exact False.elim (ha'.2.2.2 aval)
  · have hna : ¬ (33 ≤ a.val ∧ a.val ≤ 126 ∧ a.val ≠ 34 ∧ a.val ≠ 37) := by
      intro hh; exact ha (printableByte_true.mpr hh)
    have hca := escapeByteSpec_hex hna
    rw [hca] at h
    by_cases hb : printableByte b.val = true
    · have hcb : escapeByteSpec b = [b] := escapeByteSpec_print (printableByte_true.mp hb)
      rw [hcb] at h
      have hlen := congrArg List.length h
      simp at hlen
    · have hnb : ¬ (33 ≤ b.val ∧ b.val ≤ 126 ∧ b.val ≠ 34 ∧ b.val ≠ 37) := by
        intro hh; exact hb (printableByte_true.mpr hh)
      rw [escapeByteSpec_hex hnb] at h
      injection h with _ htail1
      injection htail1 with hy htail2
      injection htail2 with hz _
      have haDiv : hexDigitNat (a.val / 16) < 256 :=
        Nat.lt_trans (hexDigitNat_lt_128 (div16_bound a)) (by decide)
      have hbDiv : hexDigitNat (b.val / 16) < 256 :=
        Nat.lt_trans (hexDigitNat_lt_128 (div16_bound b)) (by decide)
      have haMod : hexDigitNat (a.val % 16) < 256 :=
        Nat.lt_trans (hexDigitNat_lt_128 (Nat.mod_lt _ (by decide : 0 < 16))) (by decide)
      have hbMod : hexDigitNat (b.val % 16) < 256 :=
        Nat.lt_trans (hexDigitNat_lt_128 (Nat.mod_lt _ (by decide : 0 < 16))) (by decide)
      have hdiv : a.val / 16 = b.val / 16 :=
        hexDigitNat_inj (div16_bound a) (div16_bound b)
          (nbyte_inj_of_lt haDiv hbDiv hy)
      have hmod : a.val % 16 = b.val % 16 :=
        hexDigitNat_inj (Nat.mod_lt _ (by decide : 0 < 16))
          (Nat.mod_lt _ (by decide : 0 < 16)) (nbyte_inj_of_lt haMod hbMod hz)
      apply UScalar.val_inj
      calc a.val = 16 * (a.val / 16) + a.val % 16 := (Nat.div_add_mod a.val 16).symm
        _ = 16 * (b.val / 16) + b.val % 16 := by rw [hdiv, hmod]
        _ = b.val := Nat.div_add_mod b.val 16

private theorem flatMap_escapeByteSpec_injective_aux :
    ∀ (xs ys : List Std.U8),
      xs.flatMap escapeByteSpec = ys.flatMap escapeByteSpec → xs = ys := by
  intro xs
  induction xs with
  | nil =>
    intro ys h
    cases ys with
    | nil => rfl
    | cons b ys =>
      have hb := escapeByteSpec_length_pos b
      simp only [List.flatMap_nil, List.flatMap_cons] at h
      have hlen := congrArg List.length h
      simp only [List.length_nil, List.length_append] at hlen
      omega
  | cons a xs ih =>
    intro ys h
    cases ys with
    | nil =>
      have haLen := escapeByteSpec_length_pos a
      simp only [List.flatMap_cons, List.flatMap_nil] at h
      have hlen := congrArg List.length h
      simp only [List.length_append, List.length_nil] at hlen
      omega
    | cons b ys =>
      simp only [List.flatMap_cons] at h
      by_cases ha : printableByte a.val = true
      · have hca : escapeByteSpec a = [a] := escapeByteSpec_print (printableByte_true.mp ha)
        rw [hca] at h
        simp only [List.singleton_append] at h
        by_cases hb : printableByte b.val = true
        · have hcb : escapeByteSpec b = [b] := escapeByteSpec_print (printableByte_true.mp hb)
          rw [hcb] at h
          simp only [List.singleton_append] at h
          injection h with hab htail
          subst a
          congr 1
          exact ih ys htail
        · have hnb : ¬ (33 ≤ b.val ∧ b.val ≤ 126 ∧ b.val ≠ 34 ∧ b.val ≠ 37) := by
            intro hh; exact hb (printableByte_true.mpr hh)
          rw [escapeByteSpec_hex hnb] at h
          simp only [List.cons_append, List.nil_append] at h
          injection h with hfirst _
          have aval := congrArg UScalar.val hfirst
          simp [nbyte] at aval
          have ha' := printableByte_true.mp ha
          exact False.elim (ha'.2.2.2 aval)
      · have hna : ¬ (33 ≤ a.val ∧ a.val ≤ 126 ∧ a.val ≠ 34 ∧ a.val ≠ 37) := by
          intro hh; exact ha (printableByte_true.mpr hh)
        rw [escapeByteSpec_hex hna] at h
        by_cases hb : printableByte b.val = true
        · have hcb : escapeByteSpec b = [b] := escapeByteSpec_print (printableByte_true.mp hb)
          rw [hcb] at h
          simp only [List.singleton_append] at h
          injection h with hfirst _
          have bval := congrArg UScalar.val hfirst
          simp [nbyte] at bval
          have hb' := printableByte_true.mp hb
          exact False.elim (hb'.2.2.2 bval.symm)
        · have hnb : ¬ (33 ≤ b.val ∧ b.val ≤ 126 ∧ b.val ≠ 34 ∧ b.val ≠ 37) := by
            intro hh; exact hb (printableByte_true.mpr hh)
          rw [escapeByteSpec_hex hnb] at h
          simp only [List.cons_append, List.nil_append] at h
          injection h with _ htail1
          injection htail1 with hy htail2
          injection htail2 with hz htail3
          have hcodes : escapeByteSpec a = escapeByteSpec b := by
            rw [escapeByteSpec_hex hna, escapeByteSpec_hex hnb]
            simp [hy, hz]
          have hab := escapeByteSpec_injective hcodes
          subst a
          congr 1
          exact ih ys htail3

private theorem flatMap_escapeByteSpec_injective :
    Function.Injective (fun xs : List Std.U8 => xs.flatMap escapeByteSpec) := by
  intro xs ys h
  exact flatMap_escapeByteSpec_injective_aux xs ys h

theorem escapeBytes_injective : Function.Injective escapeBytes := by
  intro xs ys h
  rw [escapeBytes_eq, escapeBytes_eq] at h
  apply flatMap_escapeByteSpec_injective
  exact List.append_cancel_left (List.append_cancel_right h)

theorem escapeByteSpec_cases (b : Std.U8) :
    (printableByte b.val = true ∧ escapeByteSpec b = [b]) ∨
    (printableByte b.val = false ∧ escapeByteSpec b =
      [nbyte 37, nbyte (hexDigitNat (b.val / 16)),
        nbyte (hexDigitNat (b.val % 16))]) := by
  by_cases hp : printableByte b.val = true
  · left
    exact ⟨hp, escapeByteSpec_print (printableByte_true.mp hp)⟩
  · right
    have hpFalse : printableByte b.val = false := by
      cases h : printableByte b.val <;> simp_all
    have hn : ¬ (33 ≤ b.val ∧ b.val ≤ 126 ∧ b.val ≠ 34 ∧ b.val ≠ 37) := by
      intro hh; exact hp (printableByte_true.mpr hh)
    exact ⟨hpFalse, escapeByteSpec_hex hn⟩

theorem catalog_etag_quoted_shape (self : descriptor.Catalog)
    (hroom : (etagSpec self).length + 21 < UScalarTy.Usize.size) :
    ∃ out : name.Text, descriptor.Catalog.etag self = .ok out ∧
      out.val = escapeBytes (canonicalSpec self) ∧
      out.val = tag 34 ++ (canonicalSpec self).flatMap escapeByteSpec ++ tag 34 ∧
      out.val.head? = some (nbyte 34) ∧
      out.val.getLast? = some (nbyte 34) ∧
      Utf8Valid out.val ∧
      (∀ b ∈ out.val, b.val < 128) := by
  obtain ⟨out, h, hval⟩ := catalog_etag_exact self hroom
  have hesc : out.val = escapeBytes (canonicalSpec self) := by
    simpa [etagSpec] using hval
  refine ⟨out, h, hesc, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hesc, escapeBytes_eq]
  · rw [hesc, escapeBytes_eq]
    simp [tag]
  · rw [hesc, escapeBytes_eq]
    simp [tag, List.getLast?_cons]
  · rw [hesc]
    exact Utf8Valid.of_ascii (escapeBytes_ascii (canonicalSpec self))
  · rw [hesc]
    exact escapeBytes_ascii (canonicalSpec self)

theorem catalog_etag_eq_implies_canonical_eq
    (a b : descriptor.Catalog)
    (hra : (etagSpec a).length + 21 < UScalarTy.Usize.size)
    (hrb : (etagSpec b).length + 21 < UScalarTy.Usize.size)
    {ta tb : name.Text}
    (ha : descriptor.Catalog.etag a = .ok ta)
    (hb : descriptor.Catalog.etag b = .ok tb)
    (heq : ta = tb) : canonicalSpec a = canonicalSpec b := by
  obtain ⟨oa, haEq, hvala⟩ := catalog_etag_exact a hra
  obtain ⟨ob, hbEq, hvalb⟩ := catalog_etag_exact b hrb
  have hoa : ta = oa := Result.ok.inj (ha.symm.trans haEq)
  have hob : tb = ob := Result.ok.inj (hb.symm.trans hbEq)
  have hvaleq : oa.val = ob.val := by
    have hval := congrArg (fun t : name.Text => t.val) heq
    rw [hoa, hob] at hval
    exact hval
  have hesc : escapeBytes (canonicalSpec a) = escapeBytes (canonicalSpec b) := by
    calc escapeBytes (canonicalSpec a) = oa.val := hvala.symm
      _ = ob.val := hvaleq
      _ = escapeBytes (canonicalSpec b) := by simpa [etagSpec] using hvalb
  exact escapeBytes_injective hesc

theorem canonical_change_changes_etag
    (a b : descriptor.Catalog)
    (hra : (etagSpec a).length + 21 < UScalarTy.Usize.size)
    (hrb : (etagSpec b).length + 21 < UScalarTy.Usize.size)
    {ta tb : name.Text}
    (ha : descriptor.Catalog.etag a = .ok ta)
    (hb : descriptor.Catalog.etag b = .ok tb)
    (hchange : canonicalSpec a ≠ canonicalSpec b) : ta ≠ tb := by
  intro heq
  exact hchange (catalog_etag_eq_implies_canonical_eq a b hra hrb ha hb heq)

theorem catalog_etag_no_failure_under_capacity (self : descriptor.Catalog)
    (hroom : (etagSpec self).length + 21 < UScalarTy.Usize.size) :
    (∃ out : name.Text, descriptor.Catalog.etag self = .ok out) ∧
      descriptor.Catalog.etag self ≠ .exhausted ∧
      (∀ e : Error, descriptor.Catalog.etag self ≠ .fail e) := by
  obtain ⟨out, h, _⟩ := catalog_etag_exact self hroom
  refine ⟨⟨out, h⟩, ?_, ?_⟩
  · rw [h]; intro hc; cases hc
  · intro e; rw [h]; intro hc; cases hc

theorem schema_decode_parse_ok (bytes : Slice Std.U8)
    (record : descriptor.record.Record)
    (hparse : descriptor.record.Record.parse bytes = Result.ok (core.result.Result.Ok record)) :
    descriptor.schema.Schema.decode bytes =
      (do
        let s := alloc.vec.Vec.deref record.fields
        let iter ← core.slice.Slice.iter s
        descriptor.schema.Schema.decode_loop iter
          { files := alloc.vec.Vec.new descriptor.schema.File,
            messages := alloc.vec.Vec.new descriptor.schema.Message,
            enums := alloc.vec.Vec.new descriptor.schema.Enum,
            services := alloc.vec.Vec.new descriptor.schema.Service,
            extensions := alloc.vec.Vec.new descriptor.schema.Extension }) := by
  unfold descriptor.schema.Schema.decode
  simp [hparse, AuthzProof.Primitives.branch_exact, bind_ok]

theorem schema_decode_parse_err (bytes : Slice Std.U8)
    (error : descriptor.RegistrationError)
    (hparse : descriptor.record.Record.parse bytes =
      Result.ok (core.result.Result.Err error)) :
    descriptor.schema.Schema.decode bytes =
      Result.ok (core.result.Result.Err error) := by
  unfold descriptor.schema.Schema.decode
  simp [hparse, AuthzProof.Primitives.branch_exact,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame, bind_ok]

theorem schema_decode_parse_fail (bytes : Slice Std.U8) (error : Error)
    (hparse : descriptor.record.Record.parse bytes = Result.fail error) :
    descriptor.schema.Schema.decode bytes = Result.fail error := by
  unfold descriptor.schema.Schema.decode
  simp [hparse]

theorem schema_decode_parse_exhausted (bytes : Slice Std.U8)
    (hparse : descriptor.record.Record.parse bytes = Result.exhausted) :
    descriptor.schema.Schema.decode bytes = Result.exhausted := by
  unfold descriptor.schema.Schema.decode
  simp [hparse]

theorem catalog_interpret_decode_err (descriptors : Slice Std.U8) (service : Str)
    (error : descriptor.RegistrationError)
    (hdecode : descriptor.schema.Schema.decode descriptors =
      Result.ok (core.result.Result.Err error)) :
    descriptor.register.Catalog.interpret descriptors service =
      Result.ok (core.result.Result.Err error) := by
  unfold descriptor.register.Catalog.interpret
  simp [hdecode, AuthzProof.Primitives.branch_exact,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame, bind_ok]

theorem catalog_interpret_decode_fail (descriptors : Slice Std.U8) (service : Str)
    (error : Error)
    (hdecode : descriptor.schema.Schema.decode descriptors = Result.fail error) :
    descriptor.register.Catalog.interpret descriptors service = Result.fail error := by
  unfold descriptor.register.Catalog.interpret
  simp [hdecode]

theorem catalog_interpret_decode_exhausted (descriptors : Slice Std.U8) (service : Str)
    (hdecode : descriptor.schema.Schema.decode descriptors = Result.exhausted) :
    descriptor.register.Catalog.interpret descriptors service = Result.exhausted := by
  unfold descriptor.register.Catalog.interpret
  simp [hdecode]

theorem catalog_interpret_missing_service (descriptors : Slice Std.U8) (service : Str)
    (schema : descriptor.schema.Schema) (selected_name : name.Text)
    (hdecode : descriptor.schema.Schema.decode descriptors =
      Result.ok (core.result.Result.Ok schema))
    (hfrom : name.Text.Insts.CoreConvertFromShared0Str.from service = Result.ok selected_name)
    (hidx : descriptor.register.service_index schema selected_name = Result.ok none) :
    descriptor.register.Catalog.interpret descriptors service =
      Result.ok (core.result.Result.Err descriptor.RegistrationError.MissingService) := by
  unfold descriptor.register.Catalog.interpret
  simp [hdecode, AuthzProof.Primitives.branch_exact, hfrom, hidx, bind_ok]

theorem push_capacity_failure_exact (out : alloc.vec.Vec Std.U8) (b : Std.U8)
    (error : Error) :
    alloc.vec.Vec.push out b = Result.fail error ↔
      UScalarTy.Usize.size ≤ out.val.length + 1 ∧ error = .maximumSizeExceeded :=
  alloc.vec.Vec.push_eq_fail_iff

theorem push_usize_dec_max_exhausted :
    descriptor.push_usize_dec (alloc.vec.Vec.new Std.U8)
      (⟨18446744073709551615, by decide⟩ : Std.Usize) = Result.exhausted := by
  decide

theorem catalog_interpret_from_fail (descriptors : Slice Std.U8) (service : Str)
    (schema : descriptor.schema.Schema) (error : Error)
    (hdecode : descriptor.schema.Schema.decode descriptors =
      Result.ok (core.result.Result.Ok schema))
    (hfrom : name.Text.Insts.CoreConvertFromShared0Str.from service = Result.fail error) :
    descriptor.register.Catalog.interpret descriptors service = Result.fail error := by
  unfold descriptor.register.Catalog.interpret
  simp [hdecode, AuthzProof.Primitives.branch_exact, hfrom, bind_ok]

theorem catalog_interpret_from_exhausted (descriptors : Slice Std.U8) (service : Str)
    (schema : descriptor.schema.Schema)
    (hdecode : descriptor.schema.Schema.decode descriptors =
      Result.ok (core.result.Result.Ok schema))
    (hfrom : name.Text.Insts.CoreConvertFromShared0Str.from service = Result.exhausted) :
    descriptor.register.Catalog.interpret descriptors service = Result.exhausted := by
  unfold descriptor.register.Catalog.interpret
  simp [hdecode, AuthzProof.Primitives.branch_exact, hfrom, bind_ok]

theorem catalog_interpret_service_index_fail (descriptors : Slice Std.U8) (service : Str)
    (schema : descriptor.schema.Schema) (selected_name : name.Text) (error : Error)
    (hdecode : descriptor.schema.Schema.decode descriptors =
      Result.ok (core.result.Result.Ok schema))
    (hfrom : name.Text.Insts.CoreConvertFromShared0Str.from service = Result.ok selected_name)
    (hidx : descriptor.register.service_index schema selected_name = Result.fail error) :
    descriptor.register.Catalog.interpret descriptors service = Result.fail error := by
  unfold descriptor.register.Catalog.interpret
  simp [hdecode, AuthzProof.Primitives.branch_exact, hfrom, hidx, bind_ok]

theorem catalog_interpret_service_index_exhausted (descriptors : Slice Std.U8) (service : Str)
    (schema : descriptor.schema.Schema) (selected_name : name.Text)
    (hdecode : descriptor.schema.Schema.decode descriptors =
      Result.ok (core.result.Result.Ok schema))
    (hfrom : name.Text.Insts.CoreConvertFromShared0Str.from service = Result.ok selected_name)
    (hidx : descriptor.register.service_index schema selected_name = Result.exhausted) :
    descriptor.register.Catalog.interpret descriptors service = Result.exhausted := by
  unfold descriptor.register.Catalog.interpret
  simp [hdecode, AuthzProof.Primitives.branch_exact, hfrom, hidx, bind_ok]


theorem decLsd_digits_lt_ten (fuel value : Nat) :
    ∀ d ∈ decLsd fuel value, d < 10 := by
  induction fuel generalizing value with
  | zero => intro d hd; simp [decLsd] at hd
  | succ fuel ih =>
    intro d hd
    by_cases hv : value = 0
    · simp [decLsd, hv] at hd
    · rw [decLsd_succ_of_ne_zero fuel value hv] at hd
      simp only [List.mem_cons] at hd
      rcases hd with rfl | hd
      · exact Nat.mod_lt _ (by decide)
      · exact ih (value / 10) d hd

theorem decNats_digits_lt_ten (n : Nat) :
    ∀ d ∈ decNats n, d < 10 := by
  intro d hd
  unfold decNats at hd
  by_cases hn : n = 0
  · simp [hn] at hd; subst d; decide
  · simp [hn] at hd
    exact decLsd_digits_lt_ten 24 n d hd

theorem decBytes_digit (n : Nat) :
    ∀ b ∈ decBytes n, 48 ≤ b.val ∧ b.val ≤ 57 := by
  intro b hb
  unfold decBytes at hb
  rw [List.mem_map] at hb
  rcases hb with ⟨d, hd, rfl⟩
  have hd10 := decNats_digits_lt_ten n d hd
  have hmod : (48 + d) % 256 = 48 + d := Nat.mod_eq_of_lt (by omega)
  constructor
  · show (nbyte (48 + d)).val ≥ 48
    simp [nbyte, hmod]
  · show (nbyte (48 + d)).val ≤ 57
    simp [nbyte, hmod]
    omega

theorem decBytes_length_pos' (n : Nat) : 0 < (decBytes n).length := by
  have := decBytes_length_pos n
  omega

private def lsdValue : List Nat → Nat
  | [] => 0
  | d :: ds => d + 10 * lsdValue ds

private def msdValue (ds : List Nat) : Nat :=
  ds.foldl (fun acc d => acc * 10 + d) 0

private theorem lsdValue_decLsd (fuel value : Nat) (h : value < 10 ^ fuel) :
    lsdValue (decLsd fuel value) = value := by
  induction fuel generalizing value with
  | zero =>
    simp only [Nat.pow_zero] at h
    have hv : value = 0 := by omega
    simp [decLsd, hv, lsdValue]
  | succ fuel ih =>
    by_cases hv : value = 0
    · simp [decLsd, hv, lsdValue]
    · rw [decLsd_succ_of_ne_zero fuel value hv]
      simp only [lsdValue]
      have hdiv : value / 10 < 10 ^ fuel := by
        rw [Nat.pow_succ] at h
        exact Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact h)
      rw [ih (value / 10) hdiv]
      have hdm := Nat.div_add_mod value 10
      change 10 * (value / 10) + value % 10 = value at hdm
      omega

private theorem msdValue_reverse_eq_lsdValue (ds : List Nat) :
    msdValue ds.reverse = lsdValue ds := by
  unfold msdValue
  induction ds with
  | nil => rfl
  | cons d rest ih =>
    rw [List.reverse_cons, List.foldl_append, List.foldl_cons, List.foldl_nil]
    have step : List.foldl (fun acc x => acc * 10 + x) 0 rest.reverse = lsdValue rest := by
      simpa [msdValue] using ih
    rw [step]
    simp only [lsdValue]
    omega

private theorem decNats_value (n : Nat) (hn : n < 10 ^ 24) :
    msdValue (decNats n) = n := by
  unfold decNats
  by_cases h0 : n = 0
  · simp [h0, msdValue]
  · rw [ite_eq_right h0]
    rw [msdValue_reverse_eq_lsdValue]
    exact lsdValue_decLsd 24 n hn


private theorem map_digit_nbyte {ds : List Nat} (hds : ∀ d ∈ ds, d < 10) :
    (ds.map (fun d => nbyte (48 + d))).map (fun b : Std.U8 => b.val - 48) = ds := by
  induction ds with
  | nil => rfl
  | cons d rest ih =>
    simp only [List.map_cons]
    congr 1
    · have hd := hds d (by simp)
      have hmod : (48 + d) % 256 = 48 + d := Nat.mod_eq_of_lt (by omega)
      simp [nbyte, hmod]
    · exact ih (fun x hx => hds x (by simp [hx]))

private theorem decBytes_digits_map (n : Nat) :
    (decBytes n).map (fun b : Std.U8 => b.val - 48) = decNats n := by
  unfold decBytes
  exact map_digit_nbyte (fun d hd => decNats_digits_lt_ten n d hd)

private theorem lt_ten_pow_twenty_four_of_lt_size {n : Nat}
    (h : n < UScalarTy.Usize.size) : n < 10 ^ 24 := by
  have hsize : UScalarTy.Usize.size = 18446744073709551616 := rfl
  have hpow : (10 : Nat) ^ 24 = 1000000000000000000000000 := by decide
  omega

private theorem decBytes_injective_bounded {n m : Nat}
    (hn : n < UScalarTy.Usize.size) (hm : m < UScalarTy.Usize.size)
    (h : decBytes n = decBytes m) : n = m := by
  have hmap := congrArg (List.map (fun b : Std.U8 => b.val - 48)) h
  rw [decBytes_digits_map, decBytes_digits_map] at hmap
  have hv := congrArg msdValue hmap
  rw [decNats_value n (lt_ten_pow_twenty_four_of_lt_size hn),
    decNats_value m (lt_ten_pow_twenty_four_of_lt_size hm)] at hv
  exact hv

private def PrefixFree {α : Type} (enc : α → List Std.U8) : Prop :=
  ∀ a b, enc a <+: enc b → a = b

private theorem prefix_or_prefix_of_append_prefix {α : Type} (X Y U V : List α)
    (h : X ++ U <+: Y ++ V) : X <+: Y ∨ Y <+: X := by
  by_cases hlen : X.length ≤ Y.length
  · left
    apply List.prefix_iff_eq_take.mpr
    have ht := List.prefix_iff_eq_take.mp h
    have h1 : List.take X.length (X ++ U) =
        List.take X.length (List.take (X ++ U).length (Y ++ V)) :=
      congrArg (List.take X.length) ht
    rw [List.take_left, List.take_take,
      Nat.min_eq_left (by simp : X.length ≤ (X ++ U).length)] at h1
    rw [List.take_append_of_le_length hlen] at h1
    exact h1
  · right
    have hle : Y.length ≤ X.length := Nat.le_of_not_ge hlen
    have ht := List.prefix_iff_eq_take.mp h
    have htake : List.take Y.length (X ++ U) = Y := by
      have hmin : Y.length ≤ (X ++ U).length := by
        simp only [List.length_append]; omega
      have h1 : List.take Y.length (X ++ U) =
          List.take Y.length (List.take (X ++ U).length (Y ++ V)) :=
        congrArg (List.take Y.length) ht
      rw [List.take_take, Nat.min_eq_left hmin, List.take_left] at h1
      exact h1
    rw [List.take_append_of_le_length hle] at htake
    exact List.prefix_iff_eq_take.mpr htake.symm

private theorem prefix_of_prefix_append_left {α : Type} {X P Q : List α}
    (h : X ++ P <+: X ++ Q) : P <+: Q := by
  rcases h with ⟨t, ht⟩
  refine ⟨t, ?_⟩
  rw [List.append_assoc] at ht
  exact List.append_cancel_left ht

private theorem flatMap_prefix {α : Type} {enc : α → List Std.U8}
    (hpf : PrefixFree enc) (hne : ∀ a, enc a ≠ [])
    (xs ys : List α)
    (h : xs.flatMap enc <+: ys.flatMap enc) : xs <+: ys := by
  induction xs generalizing ys with
  | nil => exact List.nil_prefix
  | cons a xs ih =>
    cases ys with
    | nil =>
      rcases h with ⟨t, ht⟩
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_assoc] at ht
      have hlength : (enc a).length = 0 := by
        have hh := congrArg List.length ht
        simp only [List.length_append, List.length_nil] at hh
        omega
      have hempty : enc a = [] := List.length_eq_zero_iff.mp hlength
      exact False.elim (hne a hempty)
    | cons b ys =>
      simp only [List.flatMap_cons] at h
      rcases prefix_or_prefix_of_append_prefix (enc a) (enc b)
          (xs.flatMap enc) (ys.flatMap enc) h with hpre | hpre
      · have hab : a = b := hpf a b hpre
        subst b
        have htail := prefix_of_prefix_append_left h
        have hxs := ih ys htail
        exact List.cons_prefix_cons.mpr ⟨rfl, hxs⟩
      · have hba : b = a := hpf b a hpre
        subst b
        have htail := prefix_of_prefix_append_left h
        have hxs := ih ys htail
        exact List.cons_prefix_cons.mpr ⟨rfl, hxs⟩

private theorem decBytes_delim_eq {n m : Nat}
    (hn : n < UScalarTy.Usize.size) (hm : m < UScalarTy.Usize.size)
    {openByte : Std.U8}
    (hopen : ¬ (48 ≤ openByte.val ∧ openByte.val ≤ 57))
    {A B : List Std.U8}
    (h : decBytes n ++ (openByte :: A) = decBytes m ++ (openByte :: B)) :
    n = m ∧ A = B := by
  let ln := (decBytes n).length
  let lm := (decBytes m).length
  have hlenEq : ln = lm := by
    by_cases hlt : ln < lm
    · exfalso
      have hget := congrArg (fun l : List Std.U8 => l[ln]?) h
      have hlhs : (decBytes n ++ (openByte :: A))[ln]? = some openByte := by
        rw [List.getElem?_append_right (by dsimp [ln]; omega)]
        have h0 : ln - (decBytes n).length = 0 := by dsimp [ln]; omega
        rw [h0]
        rfl
      have hrhs : (decBytes m ++ (openByte :: B))[ln]? =
          some (decBytes m)[ln] := by
        rw [List.getElem?_append_left (by simpa [lm] using hlt)]
        exact List.getElem?_eq_getElem (by simpa [lm] using hlt)
      rw [hlhs, hrhs] at hget
      injection hget with hbyte
      have hval := congrArg UScalar.val hbyte
      have hdig := decBytes_digit m (decBytes m)[ln]
        (List.getElem_mem (by simpa [lm] using hlt))
      have hdig' : 48 ≤ openByte.val ∧ openByte.val ≤ 57 := by
        simpa [hval] using hdig
      exact hopen hdig'
    · by_cases hlt2 : lm < ln
      · exfalso
        have hget := congrArg (fun l : List Std.U8 => l[lm]?) h
        have hrhs : (decBytes m ++ (openByte :: B))[lm]? = some openByte := by
          rw [List.getElem?_append_right (by dsimp [lm]; omega)]
          have h0 : lm - (decBytes m).length = 0 := by dsimp [lm]; omega
          rw [h0]
          rfl
        have hlhs : (decBytes n ++ (openByte :: A))[lm]? =
            some (decBytes n)[lm] := by
          rw [List.getElem?_append_left (by simpa [ln] using hlt2)]
          exact List.getElem?_eq_getElem (by simpa [ln] using hlt2)
        rw [hlhs, hrhs] at hget
        injection hget with hbyte
        have hval := congrArg UScalar.val hbyte
        have hdig := decBytes_digit n (decBytes n)[lm]
          (List.getElem_mem (by simpa [ln] using hlt2))
        have hdig' : 48 ≤ openByte.val ∧ openByte.val ≤ 57 := by
          simpa [hval] using hdig
        exact hopen hdig'
      · omega
  have hpre : decBytes n = decBytes m := by
    have htake := congrArg (List.take ln) h
    have hA : List.take ln (decBytes n ++ (openByte :: A)) = decBytes n := by
      rw [List.take_append_of_le_length (by dsimp [ln]; omega)]
      exact List.take_length
    have hB : List.take ln (decBytes m ++ (openByte :: B)) = decBytes m := by
      rw [List.take_append_of_le_length (by dsimp [ln, lm]; omega)]
      exact List.take_of_length_le (by dsimp [ln, lm]; omega)
    rw [hA, hB] at htake
    exact htake
  have hnm : n = m := decBytes_injective_bounded hn hm hpre
  subst m
  have htail := List.append_cancel_left h
  injection htail with _ hAB
  exact ⟨rfl, hAB⟩

private def bracketEncoder {α : Type} (openByte closeByte : Std.U8)
    (enc : α → List Std.U8) (xs : Slice α) : List Std.U8 :=
  decBytes xs.val.length ++ [openByte] ++ xs.val.flatMap enc ++ [closeByte]

private theorem bracketEncoder_prefixFree {α : Type} (openByte closeByte : Std.U8)
    (enc : α → List Std.U8)
    (hpf : PrefixFree enc) (hne : ∀ a, enc a ≠ [])
    (hopen : ¬ (48 ≤ openByte.val ∧ openByte.val ≤ 57))
    (hclose : ∀ a b t, enc a = b :: t → b ≠ closeByte) :
    PrefixFree (bracketEncoder openByte closeByte enc) := by
  intro xs ys h
  rcases h with ⟨t, ht⟩
  unfold bracketEncoder at ht
  simp only [List.append_assoc, List.singleton_append] at ht
  have hcount := decBytes_delim_eq xs.bound ys.bound hopen
    (A := xs.val.flatMap enc ++ ([closeByte] ++ t)) (B := ys.val.flatMap enc ++ [closeByte]) ht
  obtain ⟨hn, hAB⟩ := hcount
  have hpre : (xs.val.flatMap enc ++ [closeByte]) <+: (ys.val.flatMap enc ++ [closeByte]) := by
    exact ⟨t, by simpa [List.append_assoc] using hAB⟩
  have hlen : (xs.val.flatMap enc).length ≤ (ys.val.flatMap enc).length := by
    have hplen := hpre.length_le
    simp only [List.length_append, List.length_singleton] at hplen
    omega
  rcases prefix_or_prefix_of_append_prefix (xs.val.flatMap enc) (ys.val.flatMap enc)
      [closeByte] [closeByte] hpre with hxy | hyx
  · have hxs := flatMap_prefix hpf hne xs.val ys.val hxy
    rcases hxs with ⟨r, hr⟩
    cases r with
    | nil => exact Slice.val_inj (by simpa using hr)
    | cons z zs =>
      exfalso
      -- ys.val = xs.val ++ z :: zs
      have hpre' : (xs.val.flatMap enc ++ [closeByte]) <+: (ys.val.flatMap enc ++ [closeByte]) := hpre
      have hpre2 : (xs.val.flatMap enc ++ [closeByte]) <+: (xs.val.flatMap enc ++ (enc z ++ zs.flatMap enc ++ [closeByte])) := by
        have hmap : ys.val.flatMap enc = xs.val.flatMap enc ++ (enc z ++ zs.flatMap enc) := by
          rw [← hr, List.flatMap_append, List.flatMap_cons]
        simpa [hmap, List.append_assoc] using hpre'
      have hcancel := prefix_of_prefix_append_left hpre2
      have hneZ := hne z
      cases henc : enc z with
      | nil => exact False.elim (hneZ henc)
      | cons hd tl =>
        have hpreClose : (closeByte :: []) <+: (hd :: (tl ++ zs.flatMap enc ++ [closeByte])) := by
          simpa [henc, List.append_assoc] using hcancel
        have hfirst : closeByte = hd := (List.cons_prefix_cons.mp hpreClose).1
        exact False.elim (hclose z hd tl henc hfirst.symm)
  · have heqflat : xs.val.flatMap enc = ys.val.flatMap enc := by
      rcases hyx with ⟨r, hr⟩
      have hlen_hr := congrArg List.length hr
      simp only [List.length_append] at hlen_hr
      have rlen : r.length = 0 := by omega
      have rnil : r = [] := List.length_eq_zero_iff.mp rlen
      subst r
      simp only [List.append_nil] at hr
      exact hr.symm
    have hxy := flatMap_prefix hpf hne xs.val ys.val (by rw [heqflat]; exact List.prefix_refl _)
    have hyx' := flatMap_prefix hpf hne ys.val xs.val (by rw [← heqflat]; exact List.prefix_refl _)
    have hlen1 := hxy.length_le
    have hlen2 := hyx'.length_le
    have hlen_eq : xs.val.length = ys.val.length := by omega
    have ht := List.prefix_iff_eq_take.mp hxy
    rw [hlen_eq, List.take_length] at ht
    exact Slice.val_inj ht

private structure FieldEnc (α : Type) where
  β : Type
  proj : α → β
  enc : β → List Std.U8
  hpf : PrefixFree enc

private def fieldsEncode {α : Type} : List (FieldEnc α) → α → List Std.U8
  | [], _ => []
  | f :: fs, a => f.enc (f.proj a) ++ fieldsEncode fs a

private theorem fieldsEncode_prefix_implies {α : Type}
    (fields : List (FieldEnc α)) (a b : α)
    (h : fieldsEncode fields a <+: fieldsEncode fields b) :
    ∀ f ∈ fields, f.proj a = f.proj b := by
  induction fields with
  | nil => intro f hf; simp at hf
  | cons g gs ih =>
    intro f hf
    simp only [fieldsEncode] at h
    have hg : g.proj a = g.proj b := by
      rcases prefix_or_prefix_of_append_prefix (g.enc (g.proj a)) (g.enc (g.proj b))
          (fieldsEncode gs a) (fieldsEncode gs b) h with hpre | hpre
      · exact g.hpf _ _ hpre
      · exact (g.hpf _ _ hpre).symm
    have htail : fieldsEncode gs a <+: fieldsEncode gs b := by
      have hh := h
      rw [← congrArg g.enc hg] at hh
      exact prefix_of_prefix_append_left hh
    rcases List.mem_cons.mp hf with rfl | hf'
    · exact hg
    · exact ih htail f hf'

private theorem prefixFree_fieldsEncode {α : Type} (fields : List (FieldEnc α))
    (hsep : ∀ a b : α, (∀ f ∈ fields, f.proj a = f.proj b) → a = b) :
    PrefixFree (fieldsEncode fields) := by
  intro a b h
  exact hsep a b (fieldsEncode_prefix_implies fields a b h)

private theorem prefixFree_single {α : Type} {f : α → Std.U8}
    (hinj : Function.Injective f) :
    PrefixFree (fun a => [f a]) := by
  intro a b h
  have ht := List.prefix_iff_eq_take.mp h
  have heq : f a = f b := by
    have hh := ht
    simp at hh
    exact hh
  exact hinj heq

private theorem prefixFree_lenPrefixedText :
    PrefixFree (fun t : name.Text => lenPrefixed t.val) := by
  intro a b h
  rcases h with ⟨t, ht⟩
  unfold lenPrefixed at ht
  have hdelim : decBytes a.val.length ++
      (nbyte 58 :: (a.val ++ (nbyte 59 :: t))) =
      decBytes b.val.length ++
      (nbyte 58 :: (b.val ++ (nbyte 59 :: []))) := by
    simpa only [tag, List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] using ht
  have hopen : ¬ (48 ≤ (nbyte 58).val ∧ (nbyte 58).val ≤ 57) := by
    simp [nbyte]
  obtain ⟨hlen, hAB⟩ :=
    decBytes_delim_eq a.bound b.bound hopen hdelim
  have hAB' : a.val ++ (nbyte 59 :: t) = b.val ++ [nbyte 59] := by
    simpa using hAB
  obtain ⟨hval, _⟩ := List.append_inj hAB' (by simpa using hlen)
  exact Slice.val_inj hval

private theorem classByte_injective : Function.Injective classByte := by
  intro a b h
  cases a <;> cases b <;>
    first
    | rfl
    | (exfalso
       have hv := congrArg UScalar.val h
       simp [classByte, nbyte] at hv
       try omega)

private theorem prefixFree_classByte :
    PrefixFree (fun c : descriptor.AccessClass => [classByte c]) :=
  prefixFree_single classByte_injective

private theorem flagBool_injective :
    Function.Injective (fun b : Bool => nbyte (if b then 49 else 48)) := by
  intro a b h
  cases a <;> cases b <;>
    first
    | rfl
    | (exfalso
       have hv := congrArg UScalar.val h
       simp [nbyte] at hv
       try omega)

private theorem prefixFree_flagBool :
    PrefixFree (fun b : Bool => flag b 49 48) := by
  change PrefixFree (fun b : Bool => [nbyte (if b then 49 else 48)])
  exact prefixFree_single flagBool_injective

private theorem prefixFree_of_fieldsEncode {α : Type} (spec : α → List Std.U8)
    (fields : List (FieldEnc α))
    (heq : ∀ a, spec a = fieldsEncode fields a)
    (hsep : ∀ a b, (∀ f ∈ fields, f.proj a = f.proj b) → a = b) :
    PrefixFree spec := by
  intro a b h
  rw [heq a, heq b] at h
  exact prefixFree_fieldsEncode fields hsep a b h

private theorem atomSpec_ne_nil (a : domain.Atom) : atomSpec a ≠ [] := by
  cases a <;> simp [atomSpec, tag]

private theorem atomSpec_first_ne (a : domain.Atom) (b : Std.U8) (t : List Std.U8)
    (h : atomSpec a = b :: t) : b.val ≠ 41 := by
  cases a with
  | Literal seg =>
    simp only [atomSpec, tag, List.singleton_append] at h
    injection h with hfirst _
    intro hb
    rw [← hfirst] at hb
    simp [nbyte] at hb
  | Id val =>
    simp only [atomSpec, tag, List.singleton_append] at h
    injection h with hfirst _
    intro hb
    rw [← hfirst] at hb
    simp [nbyte] at hb

private theorem prefixFree_atomSpec : PrefixFree atomSpec := by
  intro a b h
  cases a with
  | Literal x =>
    cases b with
    | Literal y =>
      simp only [atomSpec, tag, List.singleton_append] at h
      have htail := (List.cons_prefix_cons.mp h).2
      have hxy := prefixFree_lenPrefixedText x y htail
      subst y
      rfl
    | Id y =>
      simp only [atomSpec, tag, List.singleton_append] at h
      have hfirst := (List.cons_prefix_cons.mp h).1
      exfalso
      have hv := congrArg UScalar.val hfirst
      simp [nbyte] at hv
  | Id x =>
    cases b with
    | Literal y =>
      simp only [atomSpec, tag, List.singleton_append] at h
      have hfirst := (List.cons_prefix_cons.mp h).1
      exfalso
      have hv := congrArg UScalar.val hfirst
      simp [nbyte] at hv
    | Id y =>
      simp only [atomSpec, tag, List.singleton_append] at h
      have htail := (List.cons_prefix_cons.mp h).2
      have hxy := prefixFree_lenPrefixedText x y htail
      subst y
      rfl

private theorem patternSpec_ne_nil (p : domain.Pattern) : patternSpec p ≠ [] := by
  intro h
  have hlen := congrArg List.length h
  have hpos := decBytes_length_pos' p.atoms.val.length
  simp only [patternSpec, List.length_append, List.length_nil,
    List.length_nil] at hlen
  omega

private theorem head_of_decBytes_append {n : Nat} {rest : List Std.U8}
    {b : Std.U8} {t : List Std.U8}
    (h : decBytes n ++ rest = b :: t) : 48 ≤ b.val ∧ b.val ≤ 57 := by
  cases hdec : decBytes n with
  | nil =>
    have hpos := decBytes_length_pos' n
    rw [hdec] at hpos
    simp at hpos
  | cons d ds =>
    have hdb : d = b := by
      have hh := h
      rw [hdec] at hh
      simp only [List.cons_append] at hh
      exact (List.cons.injEq d (ds ++ rest) b t).mp hh |>.1
    rw [← hdb]
    exact decBytes_digit n d (by rw [hdec]; exact List.mem_cons_self)

private theorem patternSpec_first_digit (p : domain.Pattern) (b : Std.U8) (t : List Std.U8)
    (h : patternSpec p = b :: t) : 48 ≤ b.val ∧ b.val ≤ 57 := by
  have h' : decBytes p.atoms.val.length ++
      (tag 40 ++ p.atoms.val.flatMap atomSpec ++ tag 41) = b :: t := by
    simpa only [patternSpec, List.append_assoc] using h
  exact head_of_decBytes_append h'

private theorem patternSpec_first_ne_bracket (p : domain.Pattern) (b : Std.U8) (t : List Std.U8)
    (h : patternSpec p = b :: t) : b.val ≠ 93 := by
  have hdig := patternSpec_first_digit p b t h
  omega

private theorem prefixFree_patternSpec : PrefixFree patternSpec := by
  intro a b h
  have h' : bracketEncoder (nbyte 40) (nbyte 41) atomSpec a.atoms <+:
      bracketEncoder (nbyte 40) (nbyte 41) atomSpec b.atoms := by
    simpa only [patternSpec, bracketEncoder, tag] using h
  have hopen : ¬ (48 ≤ (nbyte 40).val ∧ (nbyte 40).val ≤ 57) := by
    simp [nbyte]
  have hclose : ∀ (a : domain.Atom) (b : Std.U8) (t : List Std.U8),
      atomSpec a = b :: t → b ≠ nbyte 41 := by
    intro a b t ht hb
    have hne := atomSpec_first_ne a b t ht
    rw [hb] at hne
    simp [nbyte] at hne
  have hatoms := bracketEncoder_prefixFree (nbyte 40) (nbyte 41) atomSpec
    prefixFree_atomSpec atomSpec_ne_nil hopen hclose a.atoms b.atoms h'
  cases a
  cases b
  simp_all

private theorem prefixFree_patternsSpec : PrefixFree patternsSpec := by
  intro a b h
  have h' : bracketEncoder (nbyte 91) (nbyte 93) patternSpec a <+:
      bracketEncoder (nbyte 91) (nbyte 93) patternSpec b := by
    simpa only [patternsSpec, bracketEncoder, tag] using h
  have hopen : ¬ (48 ≤ (nbyte 91).val ∧ (nbyte 91).val ≤ 57) := by
    simp [nbyte]
  have hclose : ∀ (a : domain.Pattern) (b : Std.U8) (t : List Std.U8),
      patternSpec a = b :: t → b ≠ nbyte 93 := by
    intro a b t ht hb
    have hdig := patternSpec_first_digit a b t ht
    have hb93 : b.val = 93 := by
      rw [hb]; simp [nbyte]
    omega
  exact bracketEncoder_prefixFree (nbyte 91) (nbyte 93) patternSpec
    prefixFree_patternSpec patternSpec_ne_nil hopen hclose a b h'

private def permissionField1 : FieldEnc descriptor.Permission :=
  { β := name.Text, proj := fun p => p.key,
    enc := fun t => lenPrefixed t.val, hpf := prefixFree_lenPrefixedText }
private def permissionField2 : FieldEnc descriptor.Permission :=
  { β := name.Text, proj := fun p => p.resource_type,
    enc := fun t => lenPrefixed t.val, hpf := prefixFree_lenPrefixedText }
private def permissionField3 : FieldEnc descriptor.Permission :=
  { β := name.Text, proj := fun p => p.operation,
    enc := fun t => lenPrefixed t.val, hpf := prefixFree_lenPrefixedText }
private def permissionField4 : FieldEnc descriptor.Permission :=
  { β := descriptor.AccessClass, proj := fun p => p.class,
    enc := fun c => [classByte c], hpf := prefixFree_classByte }
private def permissionField5 : FieldEnc descriptor.Permission :=
  { β := Bool, proj := fun p => p.explicit_only,
    enc := fun b => flag b 49 48, hpf := prefixFree_flagBool }

private def permissionFields : List (FieldEnc descriptor.Permission) :=
  [permissionField1, permissionField2, permissionField3, permissionField4, permissionField5]

private theorem permissionSpec_eq_fieldsEncode (p : descriptor.Permission) :
    permissionSpec p = fieldsEncode permissionFields p := by
  simp [permissionSpec, permissionFields, permissionField1, permissionField2,
    permissionField3, permissionField4, permissionField5, fieldsEncode,
    List.append_assoc]

private theorem prefixFree_permissionSpec : PrefixFree permissionSpec := by
  apply prefixFree_of_fieldsEncode permissionSpec permissionFields permissionSpec_eq_fieldsEncode
  intro a b h
  have h1 : a.key = b.key := h permissionField1 (by simp [permissionFields])
  have h2 : a.resource_type = b.resource_type :=
    h permissionField2 (by simp [permissionFields])
  have h3 : a.operation = b.operation := h permissionField3 (by simp [permissionFields])
  have h4 : a.class = b.class := h permissionField4 (by simp [permissionFields])
  have h5 : a.explicit_only = b.explicit_only :=
    h permissionField5 (by simp [permissionFields])
  cases a
  cases b
  simp_all

private def keyField1 : FieldEnc descriptor.Key :=
  { β := descriptor.Permission, proj := fun k => k.permission,
    enc := permissionSpec, hpf := prefixFree_permissionSpec }
private def keyField2 : FieldEnc descriptor.Key :=
  { β := Slice domain.Pattern, proj := fun k => k.patterns,
    enc := patternsSpec, hpf := prefixFree_patternsSpec }
private def keyFields : List (FieldEnc descriptor.Key) := [keyField1, keyField2]

private theorem keySpec_eq_fieldsEncode (k : descriptor.Key) :
    keySpec k = fieldsEncode keyFields k := by
  simp [keySpec, keyFields, keyField1, keyField2, fieldsEncode]

private theorem prefixFree_keySpec : PrefixFree keySpec := by
  apply prefixFree_of_fieldsEncode keySpec keyFields keySpec_eq_fieldsEncode
  intro a b h
  have h1 : a.permission = b.permission := h keyField1 (by simp [keyFields])
  have h2 : a.patterns = b.patterns := h keyField2 (by simp [keyFields])
  cases a
  cases b
  simp_all

private def resourceField1 : FieldEnc descriptor.Resource :=
  { β := name.Text, proj := fun r => r.resource_type,
    enc := fun t => lenPrefixed t.val, hpf := prefixFree_lenPrefixedText }
private def resourceField2 : FieldEnc descriptor.Resource :=
  { β := name.Text, proj := fun r => r.plural,
    enc := fun t => lenPrefixed t.val, hpf := prefixFree_lenPrefixedText }
private def resourceField3 : FieldEnc descriptor.Resource :=
  { β := name.Text, proj := fun r => r.message,
    enc := fun t => lenPrefixed t.val, hpf := prefixFree_lenPrefixedText }
private def resourceField4 : FieldEnc descriptor.Resource :=
  { β := name.Text, proj := fun r => r.service,
    enc := fun t => lenPrefixed t.val, hpf := prefixFree_lenPrefixedText }
private def resourceField5 : FieldEnc descriptor.Resource :=
  { β := name.Text, proj := fun r => r.noun,
    enc := fun t => lenPrefixed t.val, hpf := prefixFree_lenPrefixedText }
private def resourceField6 : FieldEnc descriptor.Resource :=
  { β := name.Text, proj := fun r => r.name_field,
    enc := fun t => lenPrefixed t.val, hpf := prefixFree_lenPrefixedText }
private def resourceField7 : FieldEnc descriptor.Resource :=
  { β := Slice domain.Pattern, proj := fun r => r.patterns,
    enc := patternsSpec, hpf := prefixFree_patternsSpec }

private def resourceFields : List (FieldEnc descriptor.Resource) :=
  [resourceField1, resourceField2, resourceField3, resourceField4,
    resourceField5, resourceField6, resourceField7]

private theorem resourceSpec_eq_fieldsEncode (r : descriptor.Resource) :
    resourceSpec r = fieldsEncode resourceFields r := by
  simp [resourceSpec, resourceFields, resourceField1, resourceField2, resourceField3,
    resourceField4, resourceField5, resourceField6, resourceField7, fieldsEncode,
    List.append_assoc]

private theorem prefixFree_resourceSpec : PrefixFree resourceSpec := by
  apply prefixFree_of_fieldsEncode resourceSpec resourceFields resourceSpec_eq_fieldsEncode
  intro a b h
  have h1 : a.resource_type = b.resource_type :=
    h resourceField1 (by simp [resourceFields])
  have h2 : a.plural = b.plural := h resourceField2 (by simp [resourceFields])
  have h3 : a.message = b.message := h resourceField3 (by simp [resourceFields])
  have h4 : a.service = b.service := h resourceField4 (by simp [resourceFields])
  have h5 : a.noun = b.noun := h resourceField5 (by simp [resourceFields])
  have h6 : a.name_field = b.name_field := h resourceField6 (by simp [resourceFields])
  have h7 : a.patterns = b.patterns := h resourceField7 (by simp [resourceFields])
  cases a
  cases b
  simp_all


private theorem prefixFree_common_left {α : Type} (pre : List Std.U8)
    {enc : α → List Std.U8} (hpf : PrefixFree enc) :
    PrefixFree (fun a => pre ++ enc a) := by
  intro a b h
  exact hpf a b (prefix_of_prefix_append_left h)

private def StartsDigit (xs : List Std.U8) : Prop :=
  ∀ b t, xs = b :: t → 48 ≤ b.val ∧ b.val ≤ 57

private theorem startsDigit_append {L R : List Std.U8}
    (hL : StartsDigit L) (hne : L ≠ []) : StartsDigit (L ++ R) := by
  intro b t h
  cases hdec : L with
  | nil => exact False.elim (hne hdec)
  | cons d ds =>
    have hspec : L ++ R = d :: (ds ++ R) := by
      rw [hdec]; rfl
    rw [hspec] at h
    injection h with hd _
    have hdig := hL d ds hdec
    rw [← hd]
    exact hdig

private theorem startsDigit_lenPrefixed (bytes : List Std.U8) :
    StartsDigit (lenPrefixed bytes) := by
  intro b t h
  have h' : decBytes bytes.length ++
      (nbyte 58 :: (bytes ++ (nbyte 59 :: []))) = b :: t := by
    simpa only [lenPrefixed, tag, List.append_assoc, List.singleton_append,
      List.cons_append, List.nil_append] using h
  exact head_of_decBytes_append h'

private theorem startsDigit_of_eq_append {X L R : List Std.U8}
    (hX : X = L ++ R) (hL : StartsDigit L) (hne : L ≠ []) : StartsDigit X := by
  rw [hX]
  exact startsDigit_append hL hne

private theorem resourceSpec_ne_nil (r : descriptor.Resource) : resourceSpec r ≠ [] := by
  intro h
  have hlen := congrArg List.length h
  have hpos := lenPrefixed_length_pos r.resource_type.val
  simp only [resourceSpec, List.length_append, List.length_nil] at hlen
  omega

private theorem startsDigit_resourceSpec (r : descriptor.Resource) :
    StartsDigit (resourceSpec r) := by
  have heq : resourceSpec r =
      lenPrefixed r.resource_type.val ++
        (lenPrefixed r.plural.val ++
          (lenPrefixed r.message.val ++
            (lenPrefixed r.service.val ++
              (lenPrefixed r.noun.val ++
                (lenPrefixed r.name_field.val ++ patternsSpec r.patterns))))) := by
    simp only [resourceSpec, List.append_assoc]
  apply startsDigit_of_eq_append heq (startsDigit_lenPrefixed _)
  intro hnil
  have hpos := lenPrefixed_length_pos r.resource_type.val
  rw [hnil] at hpos
  simp at hpos

private theorem startsDigit_permissionSpec (p : descriptor.Permission) :
    StartsDigit (permissionSpec p) := by
  have heq : permissionSpec p =
      lenPrefixed p.key.val ++
        (lenPrefixed p.resource_type.val ++
          (lenPrefixed p.operation.val ++
            ([classByte p.class] ++ flag p.explicit_only 49 48))) := by
    simp only [permissionSpec, List.append_assoc]
  apply startsDigit_of_eq_append heq (startsDigit_lenPrefixed _)
  intro hnil
  have hpos := lenPrefixed_length_pos p.key.val
  rw [hnil] at hpos
  simp at hpos

private theorem permissionSpec_ne_nil (p : descriptor.Permission) :
    permissionSpec p ≠ [] := by
  intro h
  have hlen := congrArg List.length h
  have hpos := lenPrefixed_length_pos p.key.val
  simp only [permissionSpec, List.length_append, List.length_nil] at hlen
  omega

private theorem keySpec_ne_nil (k : descriptor.Key) : keySpec k ≠ [] := by
  intro h
  have hlen := congrArg List.length h
  have hpos := permissionSpec_length_pos k.permission
  simp only [keySpec, List.length_append, List.length_nil] at hlen
  omega

private theorem startsDigit_keySpec (k : descriptor.Key) : StartsDigit (keySpec k) := by
  have heq : keySpec k = permissionSpec k.permission ++ patternsSpec k.patterns := rfl
  apply startsDigit_of_eq_append heq (startsDigit_permissionSpec _) (permissionSpec_ne_nil _)

private theorem prefixFree_resourcesSpec : PrefixFree resourcesSpec := by
  let enc : Slice descriptor.Resource → List Std.U8 :=
    fun rs => tag 82 ++ bracketEncoder (nbyte 91) (nbyte 93) resourceSpec rs
  have hopen : ¬ (48 ≤ (nbyte 91).val ∧ (nbyte 91).val ≤ 57) := by simp [nbyte]
  have hclose : ∀ (a : descriptor.Resource) (b : Std.U8) (t : List Std.U8),
      resourceSpec a = b :: t → b ≠ nbyte 93 := by
    intro a b t ht hb
    have hdig := startsDigit_resourceSpec a b t ht
    have hb93 : b.val = 93 := by rw [hb]; simp [nbyte]
    omega
  have hbr := bracketEncoder_prefixFree (nbyte 91) (nbyte 93) resourceSpec
    prefixFree_resourceSpec resourceSpec_ne_nil hopen hclose
  have henc : PrefixFree enc := prefixFree_common_left (tag 82) hbr
  intro a b h
  apply henc a b
  have ha : resourcesSpec a = enc a := by
    simp only [enc, resourcesSpec, bracketEncoder, tag, List.append_assoc]
  have hb : resourcesSpec b = enc b := by
    simp only [enc, resourcesSpec, bracketEncoder, tag, List.append_assoc]
  simpa [ha, hb] using h

private theorem prefixFree_keysSpec : PrefixFree keysSpec := by
  let enc : Slice descriptor.Key → List Std.U8 :=
    fun ks => tag 75 ++ bracketEncoder (nbyte 91) (nbyte 93) keySpec ks
  have hopen : ¬ (48 ≤ (nbyte 91).val ∧ (nbyte 91).val ≤ 57) := by simp [nbyte]
  have hclose : ∀ (a : descriptor.Key) (b : Std.U8) (t : List Std.U8),
      keySpec a = b :: t → b ≠ nbyte 93 := by
    intro a b t ht hb
    have hdig := startsDigit_keySpec a b t ht
    have hb93 : b.val = 93 := by rw [hb]; simp [nbyte]
    omega
  have hbr := bracketEncoder_prefixFree (nbyte 91) (nbyte 93) keySpec
    prefixFree_keySpec keySpec_ne_nil hopen hclose
  have henc : PrefixFree enc := prefixFree_common_left (tag 75) hbr
  intro a b h
  apply henc a b
  have ha : keysSpec a = enc a := by
    simp only [enc, keysSpec, bracketEncoder, tag, List.append_assoc]
  have hb : keysSpec b = enc b := by
    simp only [enc, keysSpec, bracketEncoder, tag, List.append_assoc]
  simpa [ha, hb] using h

private theorem prefixFree_serviceSpec : PrefixFree serviceSpec := by
  intro a b h
  cases a with
  | none =>
    cases b with
    | none => rfl
    | some t =>
      simp only [serviceSpec, tag, List.singleton_append] at h
      have hfirst := (List.cons_prefix_cons.mp h).1
      exfalso
      have hv := congrArg UScalar.val hfirst
      simp [nbyte] at hv
  | some s =>
    cases b with
    | none =>
      simp only [serviceSpec, tag, List.singleton_append] at h
      have hfirst := (List.cons_prefix_cons.mp h).1
      exfalso
      have hv := congrArg UScalar.val hfirst
      simp [nbyte] at hv
    | some t =>
      simp only [serviceSpec, tag, List.singleton_append] at h
      have htail := (List.cons_prefix_cons.mp h).2
      have hst := prefixFree_lenPrefixedText s t htail
      subst t
      rfl

private theorem PrefixFree.inj {α : Type} {enc : α → List Std.U8}
    (hpf : PrefixFree enc) {a b : α} (h : enc a = enc b) : a = b :=
  hpf a b (by rw [h]; exact List.prefix_refl _)

private theorem cancel_prefixFree {α : Type} {enc : α → List Std.U8}
    (hpf : PrefixFree enc) {a b : α} {R1 R2 : List Std.U8}
    (h : enc a ++ R1 = enc b ++ R2) : a = b ∧ R1 = R2 := by
  have hpre : enc a ++ R1 <+: enc b ++ R2 := by
    exact ⟨[], by simpa using h⟩
  have hab : a = b := by
    rcases prefix_or_prefix_of_append_prefix (enc a) (enc b) R1 R2 hpre with hp | hp
    · exact hpf a b hp
    · exact (hpf b a hp).symm
  refine ⟨hab, ?_⟩
  subst b
  exact List.append_cancel_left h

private theorem methodsSpec_count_eq {a b : Slice descriptor.Method}
    (h : methodsSpec a = methodsSpec b) : a.val.length = b.val.length := by
  have h' : tag 77 ++ (decBytes a.val.length ++
        (nbyte 91 :: (a.val.flatMap methodSpec ++ (nbyte 93 :: [])))) =
      tag 77 ++ (decBytes b.val.length ++
        (nbyte 91 :: (b.val.flatMap methodSpec ++ (nbyte 93 :: [])))) := by
    simpa only [methodsSpec, tag, List.append_assoc, List.singleton_append,
      List.cons_append, List.nil_append] using h
  have h1 := List.append_cancel_left h'
  have hopen : ¬ (48 ≤ (nbyte 91).val ∧ (nbyte 91).val ≤ 57) := by simp [nbyte]
  exact (decBytes_delim_eq a.bound b.bound hopen h1).1

theorem canonicalSpec_eq_components {a b : descriptor.Catalog}
    (h : canonicalSpec a = canonicalSpec b) :
    a.service = b.service ∧
    a.resources = b.resources ∧
    a.keys = b.keys ∧
    serviceSpec a.service = serviceSpec b.service ∧
    resourcesSpec a.resources = resourcesSpec b.resources ∧
    keysSpec a.keys = keysSpec b.keys ∧
    methodsSpec a.methods = methodsSpec b.methods := by
  unfold canonicalSpec at h
  simp only [List.append_assoc] at h
  have h1 := List.append_cancel_left h
  have h2 := List.append_cancel_left h1
  obtain ⟨hserv, htail1⟩ := cancel_prefixFree prefixFree_serviceSpec h2
  obtain ⟨hres, htail2⟩ := cancel_prefixFree prefixFree_resourcesSpec htail1
  obtain ⟨hkeys, hmeth⟩ := cancel_prefixFree prefixFree_keysSpec htail2
  exact ⟨hserv, hres, hkeys, congrArg serviceSpec hserv,
    congrArg resourcesSpec hres, congrArg keysSpec hkeys, hmeth⟩

theorem catalog_etag_eq_iff_canonical_eq
    (a b : descriptor.Catalog)
    (hra : (etagSpec a).length + 21 < UScalarTy.Usize.size)
    (hrb : (etagSpec b).length + 21 < UScalarTy.Usize.size)
    {ta tb : name.Text}
    (ha : descriptor.Catalog.etag a = .ok ta)
    (hb : descriptor.Catalog.etag b = .ok tb) :
    ta = tb ↔ canonicalSpec a = canonicalSpec b := by
  constructor
  · exact catalog_etag_eq_implies_canonical_eq a b hra hrb ha hb
  · intro hcanon
    obtain ⟨oa, haEq, hvala⟩ := catalog_etag_exact a hra
    obtain ⟨ob, hbEq, hvalb⟩ := catalog_etag_exact b hrb
    have hta : ta = oa := Result.ok.inj (ha.symm.trans haEq)
    have htb : tb = ob := Result.ok.inj (hb.symm.trans hbEq)
    have hesc : escapeBytes (canonicalSpec a) = escapeBytes (canonicalSpec b) := by
      rw [hcanon]
    have hval : oa.val = ob.val := by
      calc oa.val = escapeBytes (canonicalSpec a) := by simpa [etagSpec] using hvala
        _ = escapeBytes (canonicalSpec b) := hesc
        _ = ob.val := by simpa [etagSpec] using hvalb.symm
    have hoaob : oa = ob := Slice.val_inj hval
    rw [hta, htb, hoaob]

theorem catalog_etag_eq_implies_fields
    (a b : descriptor.Catalog)
    (hra : (etagSpec a).length + 21 < UScalarTy.Usize.size)
    (hrb : (etagSpec b).length + 21 < UScalarTy.Usize.size)
    {ta tb : name.Text}
    (ha : descriptor.Catalog.etag a = .ok ta)
    (hb : descriptor.Catalog.etag b = .ok tb)
    (heq : ta = tb) :
    a.service = b.service ∧
    a.resources = b.resources ∧
    a.keys = b.keys ∧
    methodsSpec a.methods = methodsSpec b.methods ∧
    a.methods.val.length = b.methods.val.length := by
  have hcanon := catalog_etag_eq_implies_canonical_eq a b hra hrb ha hb heq
  obtain ⟨hserv, hres, hkeys, _, _, _, hmeth⟩ := canonicalSpec_eq_components hcanon
  have hcount := methodsSpec_count_eq hmeth
  exact ⟨hserv, hres, hkeys, hmeth, hcount⟩

theorem catalog_component_change_changes_etag
    (a b : descriptor.Catalog)
    (hra : (etagSpec a).length + 21 < UScalarTy.Usize.size)
    (hrb : (etagSpec b).length + 21 < UScalarTy.Usize.size)
    {ta tb : name.Text}
    (ha : descriptor.Catalog.etag a = .ok ta)
    (hb : descriptor.Catalog.etag b = .ok tb)
    (hchange : a.service ≠ b.service ∨ a.resources ≠ b.resources ∨
      a.keys ≠ b.keys ∨ methodsSpec a.methods ≠ methodsSpec b.methods) :
    ta ≠ tb := by
  intro heq
  have hfields := catalog_etag_eq_implies_fields a b hra hrb ha hb heq
  rcases hchange with h | h | h | h
  · exact h hfields.1
  · exact h hfields.2.1
  · exact h hfields.2.2.1
  · exact h hfields.2.2.2.1

theorem catalog_methods_count_change_changes_etag
    (a b : descriptor.Catalog)
    (hra : (etagSpec a).length + 21 < UScalarTy.Usize.size)
    (hrb : (etagSpec b).length + 21 < UScalarTy.Usize.size)
    {ta tb : name.Text}
    (ha : descriptor.Catalog.etag a = .ok ta)
    (hb : descriptor.Catalog.etag b = .ok tb)
    (hchange : a.methods.val.length ≠ b.methods.val.length) :
    ta ≠ tb := by
  intro heq
  have hfields := catalog_etag_eq_implies_fields a b hra hrb ha hb heq
  exact hchange hfields.2.2.2.2

theorem catalog_etag_eq_of_serialized_fields_equal
    (a b : descriptor.Catalog)
    (hra : (etagSpec a).length + 21 < UScalarTy.Usize.size)
    (hrb : (etagSpec b).length + 21 < UScalarTy.Usize.size)
    {ta tb : name.Text}
    (ha : descriptor.Catalog.etag a = .ok ta)
    (hb : descriptor.Catalog.etag b = .ok tb)
    (hserv : a.service = b.service)
    (hres : a.resources = b.resources)
    (hkeys : a.keys = b.keys)
    (hmeth : a.methods = b.methods) :
    ta = tb := by
  apply (catalog_etag_eq_iff_canonical_eq a b hra hrb ha hb).mpr
  simp only [canonicalSpec, hserv, hres, hkeys, hmeth]

theorem catalog_schema_not_serialized
    (a b : descriptor.Catalog)
    (hserv : a.service = b.service)
    (hres : a.resources = b.resources)
    (hkeys : a.keys = b.keys)
    (hmeth : a.methods = b.methods) :
    etagSpec a = etagSpec b := by
  simp only [etagSpec, canonicalSpec, hserv, hres, hkeys, hmeth]

end AuthzProof.CatalogExtraLaws

