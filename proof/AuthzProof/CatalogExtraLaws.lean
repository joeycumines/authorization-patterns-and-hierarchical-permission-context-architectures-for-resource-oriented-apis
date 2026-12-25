module
public import AuthzProof.Utf8
public import AuthzProof.Prefix
public import AuthzProof.Primitives

/-! §3.7. Byte format for `server.etag.descriptor_etag`. Decimal lengths
and escaping are shared across every kind of record.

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
  lenPrefixed p.key.bytes.val ++ lenPrefixed p.resource_type.bytes.val ++
    lenPrefixed p.operation.bytes.val ++ [classByte p.class] ++
    flag p.explicit_only 49 48

def atomSpec : domain.Atom → List Std.U8
  | .Literal text => tag 76 ++ lenPrefixed text.bytes.val
  | .Id text => tag 86 ++ lenPrefixed text.bytes.val

def patternSpec (p : domain.Pattern) : List Std.U8 :=
  decBytes p.atoms.val.length ++ tag 40 ++ p.atoms.val.flatMap atomSpec ++ tag 41

def patternsSpec (ps : Slice domain.Pattern) : List Std.U8 :=
  decBytes ps.val.length ++ tag 91 ++ ps.val.flatMap patternSpec ++ tag 93

def bindingTargetSpec : descriptor.Target → List Std.U8
  | .Root => tag 82
  | .Resource path => tag 88 ++ lenPrefixed path.bytes.val
  | .Parent path => tag 80 ++ lenPrefixed path.bytes.val
  | .ParentOf path => tag 81 ++ lenPrefixed path.bytes.val

def bindingSpec (b : descriptor.Binding) : List Std.U8 :=
  bindingTargetSpec b.target ++ patternsSpec b.patterns ++
    flag b.per_item 49 48 ++ decBytes b.wildcard_variables.val.length ++ tag 40 ++
    b.wildcard_variables.val.flatMap (fun t => lenPrefixed t.bytes.val) ++ tag 41

def dispositionSpec : descriptor.Disposition → List Std.U8
  | .Requirements => tag 81
  | .HandlerPolicy name => tag 72 ++ lenPrefixed name.bytes.val
  | .Unimplemented => tag 73
  | .Undeclared => tag 85

def itemFilterSpec : Option descriptor.Permission → List Std.U8
  | none => tag 45
  | some p => tag 70 ++ permissionSpec p

def requirementSpec (r : descriptor.Requirement) : List Std.U8 :=
  permissionSpec r.permission ++ bindingSpec r.binding ++
    match r.condition with
    | none => tag 45
    | some c => tag 67 ++ lenPrefixed c.bytes.val

def requirementsSpec (reqs : Slice descriptor.Requirement) : List Std.U8 :=
  decBytes reqs.val.length ++ tag 91 ++ reqs.val.flatMap requirementSpec ++ tag 93

def batchSpec : Option descriptor.Batch → List Std.U8
  | none => tag 45
  | some batch =>
      tag 66 ++ lenPrefixed batch.items.bytes.val ++
        (match batch.parent with
         | none => tag 45
         | some b => tag 80 ++ bindingSpec b) ++
        decBytes batch.hoisted.val.length ++ tag 40 ++
        batch.hoisted.val.flatMap (fun t => lenPrefixed t.bytes.val) ++ tag 41 ++
        (match batch.partial with
         | .Never => tag 78
         | .Always => tag 65
         | .RequestSelected => tag 81) ++
        (match batch.item_id with
         | none => tag 45
         | some id => tag 73 ++ lenPrefixed id.bytes.val) ++
        lenPrefixed batch.all_failed.bytes.val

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
        lenPrefixed address.resource_type.bytes.val ++ bindingSpec address.binding

def childSpec : Option Std.Usize → List Std.U8
  | none => tag 115
  | some child => tag 109 ++ decBytes child.val ++ tag 59

def writerFieldSpec (field : descriptor.WriteField) : List Std.U8 :=
  lenPrefixed field.name.bytes.val ++ flag field.collection 99 49 ++
    flag field.excluded 111 119 ++
    childSpec field.child ++
    (match field.oneof with
     | none => tag 48
     | some oneof => tag 49 ++ lenPrefixed oneof.bytes.val) ++
    (match field.guard with
     | none => tag 45
     | some guard => tag 103 ++ permissionSpec guard)

def writeByte : descriptor.Write → Std.U8
  | .Create => nbyte 67
  | .Update => nbyte 85
  | .Replace => nbyte 82

def writerRowSpec (row : Slice descriptor.WriteField) : List Std.U8 :=
  decBytes row.val.length ++ tag 123 ++ row.val.flatMap writerFieldSpec ++ tag 125

def writerSpec : Option descriptor.Writer → List Std.U8
  | none => tag 45
  | some writer =>
      [writeByte writer.operation] ++ flag writer.upsert_declared 49 48 ++
        lenPrefixed writer.body.bytes.val ++ bindingSpec writer.binding ++
        decBytes writer.shape.messages.val.length ++ writer.shape.messages.val.flatMap writerRowSpec

def effectByte : descriptor.MethodEffect → Std.U8
  | .ReadOnly => nbyte 82
  | .Mutating => nbyte 87
  | .Destructive => nbyte 68
  | .Unknown => nbyte 85

def methodSpec (m : descriptor.Method) : List Std.U8 :=
  lenPrefixed m.rpc.bytes.val ++ lenPrefixed m.input.bytes.val ++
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
  lenPrefixed resource.resource_type.bytes.val ++ lenPrefixed resource.plural.bytes.val ++
    lenPrefixed resource.message.bytes.val ++ lenPrefixed resource.service.bytes.val ++
    lenPrefixed resource.noun.bytes.val ++ lenPrefixed resource.name_field.bytes.val ++
    patternsSpec resource.patterns

def resourcesSpec (resources : Slice descriptor.Resource) : List Std.U8 :=
  tag 82 ++ decBytes resources.val.length ++ tag 91 ++
    resources.val.flatMap resourceSpec ++ tag 93

def serviceSpec : Option Str → List Std.U8
  | none => tag 45
  | some service => tag 83 ++ lenPrefixed service.bytes.val

def canonicalSpec (c : descriptor.Catalog) : List Std.U8 :=
  tag 118 ++ tag 49 ++ serviceSpec c.service ++ resourcesSpec c.resources ++
    keysSpec c.keys ++ methodsSpec c.methods

def hexDigitNat (value : Nat) : Nat :=
  if value < 10 then 48 + value else 97 + (value - 10)

def escapeByteNat (value : Nat) : List Nat :=
  if 33 ≤ value ∧ value ≤ 126 ∧ value ≠ 34 ∧ value ≠ 37 ∧ value ≠ 44 then [value]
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

theorem indexed_loop_exact_loop {α : Type} (arr : Slice α)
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

theorem decLsd_length_le (fuel value : Nat) :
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
  fun state => server.etag.push_usize_dec_loop0.body state.1 state.2.1 state.2.2

private theorem loop0_unfold (value : Std.Usize) (digits : alloc.vec.Vec Std.U8)
    (steps : Std.Usize) :
    server.etag.push_usize_dec_loop0 value digits steps =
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
    simp only [loop0Body, server.etag.push_usize_dec_loop0.body]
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
      · simp only [loop0Body, server.etag.push_usize_dec_loop0.body]
        rw [ite_eq_left hpos, ite_eq_right hnotlt]
      · simp only [loop0Body, server.etag.push_usize_dec_loop0.body]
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
        simp only [loop0Body, server.etag.push_usize_dec_loop0.body]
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
    ∃ out, server.etag.push_usize_dec_loop0 value digits (⟨0, by decide⟩ : Std.Usize) =
        .ok out ∧
      out.val = digits.val ++ (decLsd 24 value.val).map digitByte := by
  obtain ⟨n, out, bound, run, hout⟩ :=
    loop0_runs_aux 24 value digits (⟨0, by decide⟩ : Std.Usize) (by simp) (by simpa using hroom)
  have steps : n ≤ LoopBound.steps (value, (digits, (⟨0, by decide⟩ : Std.Usize))) := by
    change n ≤ UScalarTy.Usize.size - value.val
    omega
  have exec : server.etag.push_usize_dec_loop0 value digits (⟨0, by decide⟩ : Std.Usize) =
      .ok out := by
    rw [loop0_unfold]
    exact run.iterate_eq steps
  exact ⟨out, exec, hout⟩

private abbrev loop1Body (digits : alloc.vec.Vec Std.U8) :
    alloc.vec.Vec Std.U8 × Std.Usize →
      Result (ControlFlow (alloc.vec.Vec Std.U8 × Std.Usize) (alloc.vec.Vec Std.U8)) :=
  fun state => server.etag.push_usize_dec_loop1.body digits state.1 state.2

private theorem loop1_unfold (out digits : alloc.vec.Vec Std.U8) (i : Std.Usize) :
    server.etag.push_usize_dec_loop1 out digits i = loop (loop1Body digits) (out, i) := rfl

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
    rw [alloc.vec.Vec.index_usize_eq,alloc.vec.Vec.deref_eq,Slice.index_usize_of_lt _ _ hi1lt]
  have hpush : alloc.vec.Vec.push out digits.val[i1.val] =
      Result.ok ⟨out.val ++ [digits.val[i1.val]], by simpa using hroom⟩ :=
    alloc.vec.Vec.push_of_lt out digits.val[i1.val] hroom
  have hgt : i > (⟨0, by decide⟩ : Std.Usize) := by
    change (0 : Nat) < i.val; exact hi
  have hbody : loop1Body digits (out, i) =
      Result.ok (.cont (⟨out.val ++ [digits.val[i1.val]], by simpa using hroom⟩, i1)) := by
    simp only [loop1Body, server.etag.push_usize_dec_loop1.body]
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
      simp only [loop1Body, server.etag.push_usize_dec_loop1.body]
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
    ∃ out', server.etag.push_usize_dec_loop1 out digits i = .ok out' ∧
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
    ∃ out', server.etag.push_usize_dec out value = .ok out' ∧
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
    have hexec : server.etag.push_usize_dec out value = Result.ok out1 := by
      simp [server.etag.push_usize_dec, hval0, hpush]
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
    have hiVal : i.val = digits.val.length := digits.len_val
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
    have hexec : server.etag.push_usize_dec out value = Result.ok out' := by
      simp only [server.etag.push_usize_dec, hvalNot]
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
    ∃ out', server.etag.push_len_prefixed out bytes = .ok out' ∧
      out'.val = out.val ++ lenPrefixed bytes.val := by
  have hlenPref : (lenPrefixed bytes.val).length =
      (decBytes bytes.val.length).length + 1 + bytes.val.length + 1 := by
    simp [lenPrefixed, tag, List.length_append]
    omega
  have hdecRoom : out.val.length + (decBytes bytes.val.length).length <
      UScalarTy.Usize.size := by
    rw [hlenPref] at hroom; omega
  have hbudget : (Slice.len bytes).val + 21 ≤ UScalarTy.Usize.size := by
    rw [Slice.len_val]
    have hle : bytes.val.length ≤ (lenPrefixed bytes.val).length := by
      rw [hlenPref]; omega
    omega
  obtain ⟨out1, hpushDec, hout1⟩ :=
    push_usize_dec_exact out (Slice.len bytes) hbudget (by simpa using hdecRoom)
  have hout1' : out1.val = out.val ++ decBytes bytes.val.length := by
    simpa using hout1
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
  have hexec : server.etag.push_len_prefixed out bytes = Result.ok out4 := by
    simp only [server.etag.push_len_prefixed, bind_ok, hpushDec, hpushColon, hext, hpushSemi]
  refine ⟨out4, hexec, ?_⟩
  simp only [lenPrefixed, tag, hout4, hout3, hout2, hout1', List.append_assoc]
  rfl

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

theorem permissionSpec_length_pos (p : descriptor.Permission) :
    1 ≤ (permissionSpec p).length := by
  unfold permissionSpec
  have h := lenPrefixed_length_pos p.key.bytes.val
  simp only [List.length_append, flag, List.length_singleton]
  omega

theorem requirementSpec_length_pos (r : descriptor.Requirement) :
    1 ≤ (requirementSpec r).length := by
  unfold requirementSpec
  have h := permissionSpec_length_pos r.permission
  simp only [List.length_append]
  omega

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

theorem escapeBytes_eq (bytes : List Std.U8) :
    escapeBytes bytes = tag 34 ++ bytes.flatMap escapeByteSpec ++ tag 34 := rfl

private theorem escapeByteSpec_print {b : Std.U8}
    (hp : 33 ≤ b.val ∧ b.val ≤ 126 ∧ b.val ≠ 34 ∧ b.val ≠ 37 ∧ b.val ≠ 44) :
    escapeByteSpec b = [b] := by
  unfold escapeByteSpec escapeByteNat
  rw [ite_eq_left hp]
  simp [nbyte_val_self b]

private theorem escapeByteSpec_hex {b : Std.U8}
    (hn : ¬ (33 ≤ b.val ∧ b.val ≤ 126 ∧ b.val ≠ 34 ∧ b.val ≠ 37 ∧ b.val ≠ 44)) :
    escapeByteSpec b =
      [nbyte 37, nbyte (hexDigitNat (b.val / 16)), nbyte (hexDigitNat (b.val % 16))] := by
  unfold escapeByteSpec escapeByteNat
  rw [ite_eq_right hn]
  rfl

private theorem hex_digit_exact (value : Std.U8) (h : value.val < 16) :
    server.etag.hex_digit value = Result.ok (nbyte (hexDigitNat value.val)) := by
  by_cases hv : value.val < 10
  · have hval : (nbyte (hexDigitNat value.val)).val = 48 + value.val := by
      have hlt : 48 + value.val < 256 := by omega
      simp [hexDigitNat, hv, nbyte, Nat.mod_eq_of_lt hlt]
    have hsum : (⟨48, by decide⟩ : Std.U8) + value =
        Result.ok (nbyte (hexDigitNat value.val)) :=
      UScalar.add_eq_ok_iff.mpr hval
    have hcond : value < (⟨10, by decide⟩ : Std.U8) := by
      change value.val < 10; exact hv
    have hbody : server.etag.hex_digit value =
        (⟨48, by decide⟩ : Std.U8) + value := by
      unfold server.etag.hex_digit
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
    have hbody : server.etag.hex_digit value =
        ((value - (⟨10, by decide⟩ : Std.U8)) >>= fun i =>
          (⟨97, by decide⟩ : Std.U8) + i) := by
      unfold server.etag.hex_digit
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
  let i3 ← server.etag.hex_digit i2
  let out2 ← alloc.vec.Vec.push out1 i3
  let i4 ← b % (⟨16, by decide⟩ : Std.U8)
  let i5 ← server.etag.hex_digit i4
  alloc.vec.Vec.push out2 i5

private theorem escapeHexCode_exact (out : alloc.vec.Vec Std.U8) (b : Std.U8)
    (hn : ¬ (33 ≤ b.val ∧ b.val ≤ 126 ∧ b.val ≠ 34 ∧ b.val ≠ 37 ∧ b.val ≠ 44))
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
  decide (33 ≤ v ∧ v ≤ 126 ∧ v ≠ 34 ∧ v ≠ 37 ∧ v ≠ 44)

private theorem printableByte_true {v : Nat} :
    printableByte v = true ↔ 33 ≤ v ∧ v ≤ 126 ∧ v ≠ 34 ∧ v ≠ 37 ∧ v ≠ 44 := by
  simp [printableByte, decide_eq_true_eq]

private def quoted_escape_cont {β : Type} (out : alloc.vec.Vec Std.U8) (b : Std.U8)
    (k : alloc.vec.Vec Std.U8 → Result β) : Result β :=
  if b >= (⟨33, by decide⟩ : Std.U8) then
    if b <= (⟨126, by decide⟩ : Std.U8) then
      if b != (⟨34, by decide⟩ : Std.U8) then
        if b != (⟨37, by decide⟩ : Std.U8) then
          if b != (⟨44, by decide⟩ : Std.U8) then
            (alloc.vec.Vec.push out b >>= k)
          else escapeHexCode out b >>= k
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
      exact hp'.2.2.2.1 (by have := congrArg UScalar.val hb; exact this)
    have h44 : (b != (⟨44, by decide⟩ : Std.U8)) = true := by
      apply bne_iff_ne.mpr
      intro hb
      exact hp'.2.2.2.2 (by have := congrArg UScalar.val hb; exact this)
    simp only [quoted_escape_cont, hp, ite_true, h33, h126, h34, h37, h44]
  · have hpFalse : printableByte b.val = false := by
      cases h : printableByte b.val <;> simp_all
    simp only [hpFalse, quoted_escape_cont, Bool.false_eq_true, ite_false]
    by_cases h1 : b ≥ (⟨33, by decide⟩ : Std.U8)
    · by_cases h2 : b ≤ (⟨126, by decide⟩ : Std.U8)
      · by_cases h3 : (b != (⟨34, by decide⟩ : Std.U8)) = true
        · by_cases h4 : (b != (⟨37, by decide⟩ : Std.U8)) = true
          · by_cases h5 : (b != (⟨44, by decide⟩ : Std.U8)) = true
            · exfalso
              apply hp
              rw [printableByte_true]
              refine ⟨?_, ?_, ?_, ?_, ?_⟩
              · change 33 ≤ b.val at h1; exact h1
              · change b.val ≤ 126 at h2; exact h2
              · intro hv
                exact (bne_iff_ne.mp h3) (UScalar.val_inj hv)
              · intro hv
                exact (bne_iff_ne.mp h4) (UScalar.val_inj hv)
              · intro hv
                exact (bne_iff_ne.mp h5) (UScalar.val_inj hv)
            · simp only [ite_eq_left h1, ite_eq_left h2, ite_eq_left h3, ite_eq_left h4, ite_eq_right h5]
          · simp only [ite_eq_left h1, ite_eq_left h2, ite_eq_left h3, ite_eq_right h4]
        · simp only [ite_eq_left h1, ite_eq_left h2, ite_eq_right h3]
      · simp only [ite_eq_left h1, ite_eq_right h2]
    · simp only [ite_eq_right h1]

private theorem quoted_etag_loop_body_eq_cont (canonical : Slice Std.U8)
    (out : alloc.vec.Vec Std.U8) (i : Std.Usize) :
    server.etag.quoted_etag_loop.body canonical out i =
      (do
        let i1 := Slice.len canonical
        if i < i1 then
          let b ← Slice.index_usize canonical i
          quoted_escape_cont out b (fun o =>
            (do let i2 ← i + (⟨1, by decide⟩ : Std.Usize)
                Result.ok (ControlFlow.cont (o, i2))))
        else Result.ok (ControlFlow.done out)) := by
  simp only [server.etag.quoted_etag_loop.body, quoted_escape_cont, escapeHexCode, bind_assoc]

private theorem quoted_etag_loop_exact (canonical : Slice Std.U8)
    (out : alloc.vec.Vec Std.U8)
    (hroom : out.val.length + (canonical.val.flatMap escapeByteSpec).length + 21 <
      UScalarTy.Usize.size) :
    ∃ out', server.etag.quoted_etag_loop canonical out (⟨0, by decide⟩ : Std.Usize) =
        .ok out' ∧
      out'.val = out.val ++ canonical.val.flatMap escapeByteSpec := by
  let step := escapeByteSpec
  let loopBody := fun state : alloc.vec.Vec Std.U8 × Std.Usize =>
    server.etag.quoted_etag_loop.body canonical state.1 state.2
  have hdone : ∀ (out0 : alloc.vec.Vec Std.U8) (i : Std.Usize),
      i.val = canonical.val.length → loopBody (out0, i) = Result.ok (ControlFlow.done out0) := by
    intro out0 i hi
    have hnot : ¬ i < Slice.len canonical := by
      change ¬ i.val < canonical.len.val
      rw [Slice.len_val];omega
    simp [loopBody, server.etag.quoted_etag_loop.body, hnot]
  have hstep : ∀ (x : Std.U8) (rest : List Std.U8) (i : Std.Usize)
      (out0 : alloc.vec.Vec Std.U8),
      i.val < canonical.val.length → canonical.val.drop i.val = x :: rest →
      out0.val.length + (step x).length + 21 < UScalarTy.Usize.size →
      ∃ out0' : alloc.vec.Vec Std.U8, ∃ j : Std.Usize,
        j.val = i.val + 1 ∧ loopBody (out0, i) = Result.ok (ControlFlow.cont (out0', j)) ∧
        out0'.val = out0.val ++ step x := by
    intro b rest i out0 hi hdrop hroomStep
    have hcond : i < Slice.len canonical := by
      change i.val < canonical.len.val
      rw [Slice.len_val];exact hi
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
      have hn : ¬ (33 ≤ b.val ∧ b.val ≤ 126 ∧ b.val ≠ 34 ∧ b.val ≠ 37 ∧ b.val ≠ 44) := by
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
    have hn : ¬ (33 ≤ b.val ∧ b.val ≤ 126 ∧ b.val ≠ 34 ∧ b.val ≠ 37 ∧ b.val ≠ 44) := by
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

/-- A tag is one header value: it has no comma, which could join two values,
    and nothing that ends or breaks a header line. -/
theorem escapeBytes_one_value (bytes : List Std.U8) :
    ∀ x ∈ escapeBytes bytes, 33 ≤ x.val ∧ x.val ≠ 44 := by
  have digit {n} (h : n < 16) : 33 ≤ (nbyte (hexDigitNat n)).val ∧ (nbyte (hexDigitNat n)).val ≠ 44 := by
    rw [nbyte_val_of_lt (Nat.lt_trans (hexDigitNat_lt_128 h) (by decide))]
    unfold hexDigitNat; split <;> omega
  have quote : 33 ≤ (nbyte 34).val ∧ (nbyte 34).val ≠ 44 := by decide
  intro x hx
  rw [escapeBytes_eq, List.mem_append, List.mem_append, List.mem_flatMap] at hx
  rcases hx with (hx | ⟨b, _, hx⟩) | hx
  · obtain rfl := List.mem_singleton.mp hx; exact quote
  · by_cases hp : 33 ≤ b.val ∧ b.val ≤ 126 ∧ b.val ≠ 34 ∧ b.val ≠ 37 ∧ b.val ≠ 44
    · rw [escapeByteSpec_print hp] at hx
      obtain rfl := List.mem_singleton.mp hx; exact ⟨hp.1, hp.2.2.2.2⟩
    · rw [escapeByteSpec_hex hp] at hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · decide
      · exact digit (div16_bound b)
      · exact digit (Nat.mod_lt _ (by decide))
  · obtain rfl := List.mem_singleton.mp hx; exact quote

theorem escapeBytes_ascii (bytes : List Std.U8) :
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
    ∃ out : Str, server.etag.quoted_etag canonical = .ok out ∧
      out.bytes.val = escapeBytes canonical.val := by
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
  have hparse : alloc.string.String.from_utf8 out3 = Result.ok (.Ok ⟨out3⟩) :=
    alloc.string.String.from_utf8_ok_iff.mpr ⟨rfl,hvalid⟩
  have hloop' : server.etag.quoted_etag_loop canonical out1 (⟨0, by decide⟩ : Std.Usize) =
      Result.ok out2 := hloop
  have hexec : server.etag.quoted_etag canonical = Result.ok ⟨out3⟩ := by
    simp only [server.etag.quoted_etag, bind_ok, hpushFirst, hloop', hpushLast,
      hparse]
  exact ⟨⟨out3⟩, hexec, hout3val⟩

private theorem escapeByteSpec_length_pos (b : Std.U8) : 1 ≤ (escapeByteSpec b).length := by
  by_cases hp : printableByte b.val = true
  · have h := escapeByteSpec_print (printableByte_true.mp hp)
    rw [h]; simp
  · have hn : ¬ (33 ≤ b.val ∧ b.val ≤ 126 ∧ b.val ≠ 34 ∧ b.val ≠ 37 ∧ b.val ≠ 44) := by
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
    · have hnb : ¬ (33 ≤ b.val ∧ b.val ≤ 126 ∧ b.val ≠ 34 ∧ b.val ≠ 37 ∧ b.val ≠ 44) := by
        intro hh; exact hb (printableByte_true.mpr hh)
      rw [escapeByteSpec_hex hnb] at h
      simp only [List.cons.injEq, List.nil_eq] at h
      obtain ⟨hfirst, _⟩ := h
      have aval := congrArg UScalar.val hfirst
      simp [nbyte] at aval
      exact False.elim (ha'.2.2.2.1 aval)
  · have hna : ¬ (33 ≤ a.val ∧ a.val ≤ 126 ∧ a.val ≠ 34 ∧ a.val ≠ 37 ∧ a.val ≠ 44) := by
      intro hh; exact ha (printableByte_true.mpr hh)
    have hca := escapeByteSpec_hex hna
    rw [hca] at h
    by_cases hb : printableByte b.val = true
    · have hcb : escapeByteSpec b = [b] := escapeByteSpec_print (printableByte_true.mp hb)
      rw [hcb] at h
      have hlen := congrArg List.length h
      simp at hlen
    · have hnb : ¬ (33 ≤ b.val ∧ b.val ≤ 126 ∧ b.val ≠ 34 ∧ b.val ≠ 37 ∧ b.val ≠ 44) := by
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
        · have hnb : ¬ (33 ≤ b.val ∧ b.val ≤ 126 ∧ b.val ≠ 34 ∧ b.val ≠ 37 ∧ b.val ≠ 44) := by
            intro hh; exact hb (printableByte_true.mpr hh)
          rw [escapeByteSpec_hex hnb] at h
          simp only [List.cons_append, List.nil_append] at h
          injection h with hfirst _
          have aval := congrArg UScalar.val hfirst
          simp [nbyte] at aval
          have ha' := printableByte_true.mp ha
          exact False.elim (ha'.2.2.2.1 aval)
      · have hna : ¬ (33 ≤ a.val ∧ a.val ≤ 126 ∧ a.val ≠ 34 ∧ a.val ≠ 37 ∧ a.val ≠ 44) := by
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
          exact False.elim (hb'.2.2.2.1 bval.symm)
        · have hnb : ¬ (33 ≤ b.val ∧ b.val ≤ 126 ∧ b.val ≠ 34 ∧ b.val ≠ 37 ∧ b.val ≠ 44) := by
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
    have hn : ¬ (33 ≤ b.val ∧ b.val ≤ 126 ∧ b.val ≠ 34 ∧ b.val ≠ 37 ∧ b.val ≠ 44) := by
      intro hh; exact hp (printableByte_true.mpr hh)
    exact ⟨hpFalse, escapeByteSpec_hex hn⟩

theorem push_capacity_failure_exact (out : alloc.vec.Vec Std.U8) (b : Std.U8)
    (error : Error) :
    alloc.vec.Vec.push out b = Result.fail error ↔
      UScalarTy.Usize.size ≤ out.val.length + 1 ∧ error = .maximumSizeExceeded :=
  alloc.vec.Vec.push_eq_fail_iff

theorem push_usize_dec_max_exhausted :
    server.etag.push_usize_dec (alloc.vec.Vec.new Std.U8)
      (⟨18446744073709551615, by decide⟩ : Std.Usize) = Result.exhausted := by
  decide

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

theorem decBytes_injective_bounded {n m : Nat}
    (hn : n < UScalarTy.Usize.size) (hm : m < UScalarTy.Usize.size)
    (h : decBytes n = decBytes m) : n = m := by
  have hmap := congrArg (List.map (fun b : Std.U8 => b.val - 48)) h
  rw [decBytes_digits_map, decBytes_digits_map] at hmap
  have hv := congrArg msdValue hmap
  rw [decNats_value n (lt_ten_pow_twenty_four_of_lt_size hn),
    decNats_value m (lt_ten_pow_twenty_four_of_lt_size hm)] at hv
  exact hv

#print axioms push_len_prefixed_exact
#print axioms quoted_etag_exact
#print axioms escapeBytes_injective
end AuthzProof.CatalogExtraLaws
