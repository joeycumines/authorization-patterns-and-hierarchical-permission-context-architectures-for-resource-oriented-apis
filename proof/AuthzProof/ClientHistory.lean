module
public import AuthzProof.ClientLaws
public import AuthzProof.Pattern
public import AuthzProof.History

/-! §4.4. The client generation is a mathematical counter. Its private
representation is the shortest big-endian byte string, including the
empty string at zero. Establish both directions of the representation
before composing public calls. -/

@[expose] public section
open Aeneas.Bounded authz
namespace AuthzProof.ClientHistory

abbrev Bytes := List Std.U8
abbrev Limit : Nat := 9007199254740991

inductive Digits : Nat → Bytes → Prop
  | zero : Digits 0 []
  | next {n xs} (b : Std.U8) : Digits n xs → 0 < n * 256 + b.val →
      Digits (n * 256 + b.val) (xs ++ [b])

theorem digits_exist (n k : Nat) (lt : n < 256 ^ k) :
    ∃ xs, Digits n xs ∧ xs.length ≤ k := by
  induction k generalizing n with
  | zero =>
    have : n = 0 := by simpa using lt
    subst n; exact ⟨[], .zero, Nat.le_refl _⟩
  | succ k ih =>
    by_cases zero : n = 0
    · subst n; exact ⟨[], .zero, Nat.zero_le _⟩
    rw [Nat.pow_succ] at lt
    obtain ⟨xs, h, len⟩ := ih (n / 256) ((Nat.div_lt_iff_lt_mul (by decide)).mpr lt)
    let b : Std.U8 := ⟨n % 256, Nat.mod_lt _ (by decide : 0 < 256)⟩
    have e : n / 256 * 256 + b.val = n := by dsimp [b]; omega
    exact ⟨_, e ▸ Digits.next b h (by omega), by simp; omega⟩

private abbrev RevState := alloc.vec.Vec Std.U8 × Std.U64 × Std.Usize
private abbrev revBody := fun (x : RevState) => client.generation_bytes_loop0.body x.1 x.2.1 x.2.2

private theorem reverse_digits {xs : Bytes} (n : Std.U64) (h : Digits n.val xs)
    (v : alloc.vec.Vec Std.U8) (i : Std.Usize) (len : v.val.length = i.val)
    (fit : i.val + xs.length ≤ 16) :
    ∃ out, Runs revBody (v,n,i) (xs.length + 1) (.ok out) ∧ out.val = v.val ++ xs.reverse := by
  generalize he : n.val = m at h
  induction h generalizing v i n with
  | zero =>
    exact ⟨v, .done (by simp [revBody, client.generation_bytes_loop0.body,
      show ¬ n > (⟨0, by decide⟩ : Std.U64) from (show ¬ 0 < n.val by omega)]), by simp⟩
  | @next m xs b h pos ih =>
    simp only [List.length_append, List.length_singleton] at fit ⊢
    have bound : b.val < 256 := b.bound
    have size : UScalarTy.Usize.size = 18446744073709551616 := rfl
    let j : Std.Usize := ⟨i.val + 1, by omega⟩
    let q : Std.U64 := ⟨n.val / 256, Nat.lt_of_le_of_lt (Nat.div_le_self ..) n.bound⟩
    let r : Std.U64 := ⟨n.val % 256, by change _ < 18446744073709551616; omega⟩
    let w : alloc.vec.Vec Std.U8 := ⟨v.val ++ [b], by simp; omega⟩
    have cast : UScalar.cast .U8 r = b := by
      apply UScalar.val_inj; change n.val % 256 % 256 = b.val; omega
    have push : alloc.vec.Vec.push v b = .ok w := alloc.vec.Vec.push_eq_ok_iff.mpr rfl
    have step : revBody (v,n,i) = .ok (.cont (w,q,j)) := by
      have nz : n > (⟨0, by decide⟩ : Std.U64) := show n.val > 0 by omega
      have small : i < (⟨16, by decide⟩ : Std.Usize) := show i.val < 16 by omega
      have rem : n % (⟨256, by decide⟩ : Std.U64) = Result.ok r :=
        UScalar.mod_of_ne_zero _ _ (by decide)
      have div : n / (⟨256, by decide⟩ : Std.U64) = Result.ok q :=
        UScalar.div_of_ne_zero _ _ (by decide)
      have add : i + (⟨1, by decide⟩ : Std.Usize) = Result.ok j := UScalar.add_of_lt _ _ _
      simp only [revBody, client.generation_bytes_loop0.body, nz, small, ite_true, rem, lift,
        bind_ok, cast, push, div, add]
    obtain ⟨out, run, eq⟩ := ih q w j (by simp [w,j,len]) (by dsimp [j]; omega)
      (by dsimp [q]; omega)
    exact ⟨out, .cont step run, by simp [eq, w]⟩

private abbrev copyBody (v : alloc.vec.Vec Std.U8) :=
  fun (x : alloc.vec.Vec Std.U8 × Std.Usize) => client.generation_bytes_loop1.body v x.1 x.2

private theorem copy_digits (v : alloc.vec.Vec Std.U8) (xs : Bytes)
    (tail : Bytes) (eq : v.val = xs.reverse ++ tail)
    (out : alloc.vec.Vec Std.U8) (i : Std.Usize) (len : i.val = xs.length)
    (room : out.val.length + xs.length < UScalarTy.Usize.size) :
    ∃ result, Runs (copyBody v) (out,i) (xs.length + 1) (.ok result) ∧ result.val = out.val ++ xs := by
  induction xs generalizing tail out i with
  | nil =>
    exact ⟨out, .done (by simp [copyBody, client.generation_bytes_loop1.body,
      show ¬ i > (⟨0, by decide⟩ : Std.Usize) from (show ¬ 0 < i.val by simp [len])]), by simp⟩
  | cons b xs ih =>
    simp only [List.length_cons] at len room ⊢
    simp only [List.reverse_cons, List.append_assoc, List.singleton_append] at eq
    let j : Std.Usize := ⟨xs.length, by have := i.bound; omega⟩
    let w : alloc.vec.Vec Std.U8 := ⟨out.val ++ [b], by simp; omega⟩
    have sub : i - (⟨1, by decide⟩ : Std.Usize) = Result.ok j := by
      rw [UScalar.sub_of_le _ _ (show 1 ≤ i.val by omega)]
      exact congrArg Result.ok (UScalar.val_inj (by change i.val - 1 = xs.length; omega))
    have idx : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U8) v j = .ok b := by
      change Slice.index_usize v j = .ok b
      rw [Slice.index_usize_of_lt v j (by simp [eq,j])]
      have atB : v.val[j.val]? = some b := by
        rw [eq, List.getElem?_append_right (by simp [j])]
        simp [j]
      rw [List.getElem?_eq_getElem (by simp [eq,j])] at atB
      rw [Option.some.inj atB]
    have push : alloc.vec.Vec.push out b = .ok w := alloc.vec.Vec.push_eq_ok_iff.mpr rfl
    have step : copyBody v (out,i) = .ok (.cont (w,j)) := by
      have nz : i > (⟨0, by decide⟩ : Std.Usize) := show i.val > 0 by omega
      simp only [copyBody, client.generation_bytes_loop1.body, nz, ite_true, sub, idx, bind_ok, push]
    obtain ⟨res, run, e⟩ := ih _ eq w j rfl (by simp [w]; omega)
    exact ⟨res, .cont step run, by simp [e,w]⟩

theorem encode (n : Std.U64) : ∃ v, client.generation_bytes n = .ok v ∧ Digits n.val v.val := by
  unfold client.generation_bytes
  split
  · rename_i small
    split
    · rename_i nz
      have e : (UScalar.cast .U8 n).val = n.val := UScalar.cast_val_of_lt n small
      simp only [lift, bind_ok]
      refine ⟨⟨[UScalar.cast .U8 n], by simp; decide⟩, alloc.vec.Vec.push_eq_ok_iff.mpr rfl, ?_⟩
      have h := Digits.next (UScalar.cast .U8 n) .zero (by simp [e]; exact nz)
      simpa [e] using h
    · rename_i zero
      have z : n.val = 0 := Nat.eq_zero_of_not_pos zero
      exact ⟨_, rfl, z.symm ▸ Digits.zero⟩
  · obtain ⟨xs,h,len⟩ := digits_exist n.val 8 n.bound
    obtain ⟨v,run,eq⟩ := reverse_digits n h (alloc.vec.Vec.new _) ⟨0, by decide⟩ rfl
      (by change 0 + xs.length ≤ 16; omega)
    have rev : client.generation_bytes_loop0 (alloc.vec.Vec.new _) n ⟨0, by decide⟩ = .ok v :=
      run.iterate_eq (k := UScalarTy.Usize.size - 0) (by change _ ≤ 18446744073709551616; omega)
    simp [alloc.vec.Vec.new] at eq
    obtain ⟨out,copy,e⟩ := copy_digits v xs [] (by simp [eq]) (alloc.vec.Vec.new _)
      (alloc.vec.Vec.len v) (by change v.val.length = _; simp [eq])
      (by change 0 + xs.length < 18446744073709551616; omega)
    rw [rev, bind_ok]
    refine ⟨out, copy.iterate_eq (k := UScalarTy.Usize.size - v.val.length) ?_, ?_⟩
    · rw [eq,List.length_reverse]; change _ ≤ 18446744073709551616 - _; omega
    · rw [e]; exact h

private abbrev readBody (v : Slice Std.U8) :=
  fun (x : Std.U64 × Std.Usize) => client.generation_value_loop.body v x.1 x.2

private theorem read_prefix (v : Slice Std.U8) {n xs} (digits : Digits n xs)
    (small : n ≤ Limit) (tail : Bytes) (eq : v.val = xs ++ tail)
    (value : Std.U64) (hv : value.val = n) (i : Std.Usize) (hi : i.val = xs.length)
    {k result} (run : Runs (readBody v) (value,i) k result) :
    Runs (readBody v) (⟨0,by decide⟩,⟨0,by decide⟩) (k + xs.length) result := by
  induction digits generalizing tail value i k with
  | zero =>
    have a : value = ⟨0,by decide⟩ := UScalar.val_inj hv
    have b : i = ⟨0,by decide⟩ := UScalar.val_inj hi
    subst value i; exact run
  | @next n xs b h pos ih =>
    simp only [List.append_assoc, List.singleton_append] at eq
    simp only [List.length_append, List.length_singleton] at hi ⊢
    let j : Std.Usize := ⟨xs.length, by have := i.bound; omega⟩
    let u : Std.U64 := ⟨n, by have := value.bound; omega⟩
    have idx : Slice.index_usize v j = .ok b := by
      rw [Slice.index_usize_of_lt _ _ (by simp [eq,j])]
      have atB : v.val[j.val]? = some b := by simp [eq,j]
      rw [List.getElem?_eq_getElem (by simp [eq,j])] at atB
      rw [Option.some.inj atB]
    let byte := UScalar.cast .U64 b
    have cast : byte.val = b.val := UScalar.cast_val_of_bits_le _ (by decide)
    let maxVal : Std.U64 := ⟨Limit, by decide⟩
    have limit : client.max_generation = .ok maxVal := rfl
    have sub := UScalar.sub_of_le maxVal byte (by change byte.val ≤ Limit; omega)
    let diff : Std.U64 := ⟨Limit - byte.val, by change _ < 18446744073709551616; unfold Limit; omega⟩
    have div := UScalar.div_of_ne_zero diff (⟨256, by decide⟩ : Std.U64) (by decide)
    have mul := UScalar.mul_of_lt u (⟨256, by decide⟩ : Std.U64)
      (by change n * 256 < _; have := value.bound; omega)
    let product : Std.U64 := ⟨n * 256, by have := value.bound; omega⟩
    have add : product + byte = Result.ok value := UScalar.add_eq_ok_iff.mpr (by
      change value.val = n * 256 + byte.val; omega)
    have inc : j + (⟨1,by decide⟩ : Std.Usize) = Result.ok i := UScalar.add_eq_ok_iff.mpr hi
    have step : readBody v (u,j) = .ok (.cont (value,i)) := by
      have lt : j < Slice.len v := by change xs.length < v.val.length; simp [eq]
      simp only [readBody, client.generation_value_loop.body, lt, ite_true, idx, lift, bind_ok, limit]
      change maxVal - byte = Result.ok diff at sub
      rw [sub, bind_ok, div, bind_ok, ite_eq_right (by change ¬ n > (Limit - byte.val) / 256; omega)]
      change u * (⟨256,by decide⟩ : Std.U64) = Result.ok product at mul
      rw [mul, bind_ok, add, bind_ok, inc, bind_ok]
    rw [show k + (xs.length + 1) = k + 1 + xs.length by omega]
    exact ih (by omega) _ eq u rfl j rfl (.cont step run)

theorem decode (v : Slice Std.U8) {n} (h : Digits n v.val) (small : n ≤ Limit) :
    ∃ value, client.generation_value v = .ok (some value) ∧ value.val = n := by
  let value : Std.U64 := ⟨n, by change n < 18446744073709551616; unfold Limit at small; omega⟩
  have stop : Runs (readBody v) (value, Slice.len v) 1 (.ok (some value)) :=
    .done (by simp [readBody, client.generation_value_loop.body, show ¬ v.len < v.len from Nat.lt_irrefl _])
  have run := read_prefix v h small [] (by simp) value rfl _ rfl stop
  exact ⟨value, run.iterate_eq (k := UScalarTy.Usize.size - 0) (by have := v.bound; omega), rfl⟩

#print axioms encode
#print axioms decode

/-! First-error scans. A refusal identifies its earliest offending input.
A later invalid anchor cannot override an earlier duplicate. -/

abbrev Check := core.result.Result Unit client.ClientError

def Clear (bad : Nat → client.ClientError → Prop) (n : Nat) : Prop :=
  ∀ i, i < n → ∀ e, ¬ bad i e

def First (bad : Nat → client.ClientError → Prop) (n : Nat) : Check → Prop
  | .Ok _ => Clear bad n
  | .Err e => ∃ i, i < n ∧ Clear bad i ∧ bad i e

private theorem scan (body : Std.Usize → Result (ControlFlow Std.Usize Check))
    (bad : Nat → client.ClientError → Prop) (n : Nat) (fit : n < UScalarTy.Usize.size)
    (stop : ∀ i : Std.Usize, i.val = n → body i = .ok (.done (.Ok ())))
    (step : ∀ i : Std.Usize, i.val < n →
      ((∀ e, ¬ bad i.val e) ∧ ∃ j : Std.Usize, j.val = i.val + 1 ∧ body i = .ok (.cont j)) ∨
      ∃ e, bad i.val e ∧ body i = .ok (.done (.Err e))) :
    ∃ r, loop body ⟨0,by decide⟩ = .ok r ∧ First bad n r := by
  have go (k : Nat) (i : Std.Usize) (len : i.val + k = n) (clean : Clear bad i.val) :
      ∃ r m, Runs body i m (.ok r) ∧ m ≤ k + 1 ∧ First bad n r := by
    induction k generalizing i with
    | zero =>
      simp only [Nat.add_zero] at len
      exact ⟨_, _, .done (stop i len), by omega, len ▸ clean⟩
    | succ k ih =>
      rcases step i (by omega) with ⟨ok,j,hj,cont⟩ | ⟨e,err,done⟩
      · have next : Clear bad j.val := by
          intro x hx
          by_cases eq : x = i.val
          · exact eq ▸ ok
          · exact clean x (by omega)
        obtain ⟨r,m,run,bound,post⟩ := ih j (by omega) next
        exact ⟨_,_,.cont cont run,by omega,post⟩
      · exact ⟨_,_,.done done,by omega,i.val,by omega,clean,err⟩
  obtain ⟨r,m,run,bound,post⟩ := go n ⟨0,by decide⟩ (Nat.zero_add _)
    (fun _ h => False.elim (Nat.not_lt_zero _ h))
  exact ⟨r, run.iterate_eq (k := UScalarTy.Usize.size - 0) (by omega), post⟩

def Valid (c : client.Client) (a : name.Name) : Prop :=
  a.segments.val = [] ∨ Hierarchy.IsResource c.catalog a

def Repeats (as : Slice name.Name) (a : name.Name) (j : Nat) (e : client.ClientError) : Prop :=
  e = .DuplicateAnchor ∧ ∃ prior, as.val[j]? = some prior ∧ prior.segments.val = a.segments.val

def Problem (c : client.Client) (as : Slice name.Name) (i : Nat) (e : client.ClientError) : Prop :=
  ∃ a, as.val[i]? = some a ∧
    ((¬ Valid c a ∧ e = .InvalidAnchor) ∨ (Valid c a ∧ ∃ j, j < i ∧ Repeats as a j e))

private theorem duplicates (as : Slice name.Name) (i : Std.Usize) (hi : i.val < as.val.length) :
    ∃ r, client.Client.validate_anchor_at_loop as i ⟨0,by decide⟩ = .ok r ∧
      First (Repeats as as.val[i.val]) i.val r := by
  apply scan (client.Client.validate_anchor_at_loop.body as i) _ _ i.bound
  · intro j hj
    simp [client.Client.validate_anchor_at_loop.body,
      show ¬ j < i from (show ¬ j.val < i.val by omega)]
  · intro j hj
    have hj' := Nat.lt_trans hj hi
    simp only [client.Client.validate_anchor_at_loop.body, show j < i from hj, ite_true,
      Slice.index_usize_of_lt as j hj', Slice.index_usize_of_lt as i hi, bind_ok, nameEquality]
    by_cases same : as.val[j.val].segments.val = as.val[i.val].segments.val
    · exact .inr ⟨.DuplicateAnchor, ⟨rfl, _, List.getElem?_eq_getElem hj', same⟩, by simp [same]⟩
    · have add := UScalar.add_of_lt j (⟨1,by decide⟩ : Std.Usize)
        (show j.val + 1 < UScalarTy.Usize.size from Nat.lt_of_le_of_lt hj i.bound)
      exact .inl ⟨by simp [Repeats,List.getElem?_eq_getElem hj',same],
        ⟨j.val+1,Nat.lt_of_le_of_lt hj i.bound⟩,rfl,by simp [same,add]⟩

theorem validate (c : client.Client) (as : Slice name.Name) :
    ∃ r, client.Client.validate_anchors c as = .ok r ∧ First (Problem c as) as.val.length r := by
  apply scan (client.Client.validate_anchors_loop.body c as) _ _ as.bound
  · intro i hi
    simp [client.Client.validate_anchors_loop.body,
      show ¬ i < as.len from (show ¬ i.val < as.val.length by omega)]
  · intro i hi
    let a := as.val[i.val]
    obtain ⟨b,eq,iff⟩ : ∃ b, client.Client.valid_anchor c a = .ok b ∧ (b = true ↔ Valid c a) := by
      by_cases root : a.segments.val = []
      · exact ⟨true, by simp [client.Client.valid_anchor,nameIsRoot,root], by simp [Valid,root]⟩
      · obtain ⟨b,h,t⟩ := Hierarchy.catalog_is_resource c.catalog a
        exact ⟨b, by simp [client.Client.valid_anchor,nameIsRoot,root,h], by simp [Valid,root,t]⟩
    dsimp only [a] at eq
    have atI : as.val[i.val]? = some a := List.getElem?_eq_getElem hi
    simp only [client.Client.validate_anchors_loop.body, show i < as.len from hi, ite_true,
      client.Client.validate_anchor_at, Slice.index_usize_of_lt as i hi, bind_ok, eq]
    cases b with
    | false => exact .inr ⟨.InvalidAnchor, ⟨a,atI,.inl ⟨(fun h => by cases iff.mpr h),rfl⟩⟩, by simp⟩
    | true =>
      obtain ⟨r,check,post⟩ := duplicates as i hi
      simp only [ite_true,check,bind_ok]
      cases r with
      | Err e =>
        obtain ⟨j,lt,_,rep⟩ := post
        exact .inr ⟨e, ⟨a,atI,.inr ⟨iff.mp rfl,j,lt,rep⟩⟩,rfl⟩
      | Ok _ =>
        have add := UScalar.add_of_lt i (⟨1,by decide⟩ : Std.Usize)
          (show i.val + 1 < UScalarTy.Usize.size from Nat.lt_of_le_of_lt hi as.bound)
        refine .inl ⟨?_,⟨i.val+1,Nat.lt_of_le_of_lt hi as.bound⟩,rfl,by rw [add,bind_ok]⟩
        rintro e ⟨x,hx,bad⟩
        rw [atI] at hx
        cases hx
        rcases bad with ⟨no,_⟩ | ⟨_,j,lt,rep⟩
        · exact no (iff.mp rfl)
        · exact post j lt e rep

theorem Digits.unique {n xs ys} (h : Digits n xs) (g : Digits n ys) : xs = ys := by
  induction h generalizing ys with
  | zero =>
    generalize eq : 0 = m at g
    cases g with
    | zero => rfl
    | next => omega
  | @next n xs b h pos ih =>
    generalize eq : n * 256 + b.val = m at g
    cases g with
    | zero => omega
    | @next k ys a g _ =>
      have : b.val < 256 := b.bound
      have : a.val < 256 := a.bound
      have kn : k = n := by omega
      subst k
      rw [ih g, show b = a from UScalar.val_inj (by omega)]

def counter (c : client.Client) : Nat :=
  c.generation.val.foldl (fun n b => n * 256 + b.val) 0

theorem Digits.value {n xs} (h : Digits n xs) :
    xs.foldl (fun v b => v * 256 + b.val) 0 = n := by
  induction h with
  | zero => rfl
  | next _ _ _ ih => simp [List.foldl_append, ih]

def Ready (c : client.Client) : Prop :=
  Digits (counter c) c.generation.val ∧ counter c ≤ Limit

theorem first_unique {c as r t} (a : First (Problem c as) as.val.length r)
    (b : First (Problem c as) as.val.length t) : r = t := by
  cases r <;> cases t
  · rfl
  · obtain ⟨i,lt,_,p⟩ := b; exact False.elim (a i lt _ p)
  · obtain ⟨i,lt,_,p⟩ := a; exact False.elim (b i lt _ p)
  · obtain ⟨i,_,ci,p⟩ := a
    obtain ⟨j,_,cj,q⟩ := b
    rcases Nat.lt_trichotomy i j with lt | eq | gt
    · exact False.elim (cj i lt _ p)
    · subst j
      obtain ⟨x,hx,u⟩ := p
      obtain ⟨y,hy,v⟩ := q
      rw [hx] at hy; cases hy
      rcases u with ⟨_,rfl⟩ | ⟨_,_,_,rfl,_⟩ <;>
        rcases v with ⟨_,rfl⟩ | ⟨_,_,_,rfl,_⟩ <;> first | rfl | contradiction
    · exact False.elim (ci j gt _ q)

abbrev Anchors := alloc.vec.Vec name.Name
abbrev Reply := core.result.Result (context.Query × client.Ticket) client.ClientError

inductive Input where
  | dispatch (anchors : Anchors) (maximum : context.Profile)
  | signIn (session : name.Text)
  | refresh (catalog : descriptor.Catalog) (etag : name.Text)
  | deny (scope : Option name.Name)

/-- Each result includes the full post-state. Unit calls return no query. -/
abbrev Output := Option Reply × client.Client

def call (c : client.Client) : Input → Result Output
  | .dispatch as p => do
    let (reply, next) ← client.Client.dispatch c as p
    pure (some reply, next)
  | .signIn session => do pure (none, ← client.Client.sign_in c session)
  | .refresh catalog etag => do pure (none, ← client.Client.refresh_catalog c catalog etag)
  | .deny scope => do pure (none, ← client.Client.note_authoritative_denial c scope)

def InRange (as : Anchors) := as.val ≠ [] ∧ as.val.length ≤ 1024

/-- Independent transition rules. All failed fetches preserve the outstanding
ticket. At saturation a sign-in still cancels it and clears the old identity. -/
inductive Law (c : client.Client) : Input → Output → Prop
  | noService {as p} : c.catalog.service = none →
      Law c (.dispatch as p) (some (.Err .NoService), c)
  | empty {as p s} : c.catalog.service = some s → as.val = [] →
      Law c (.dispatch as p) (some (.Err .EmptyAnchors), c)
  | large {as p s} : c.catalog.service = some s → 1024 < as.val.length →
      Law c (.dispatch as p) (some (.Err .TooManyAnchors), c)
  | invalid {as p s e} : c.catalog.service = some s → InRange as →
      First (Problem c as) as.val.length (.Err e) →
      Law c (.dispatch as p) (some (.Err e), c)
  | full {as p s} : c.catalog.service = some s → InRange as →
      Clear (Problem c as) as.val.length → counter c = Limit →
      Law c (.dispatch as p) (some (.Err .GenerationExhausted), c)
  | sent {as p s} {v : alloc.vec.Vec Std.U8} : c.catalog.service = some s → InRange as →
      Clear (Problem c as) as.val.length → counter c < Limit → Digits (counter c + 1) v.val →
      Law c (.dispatch as p)
        (some (.Ok (⟨s,as,p,c.floor⟩, ⟨s,c.session,v,p,c.floor,false⟩)),
         {c with generation := v, pending := true})
  | signed {session} {v : alloc.vec.Vec Std.U8} :
      Digits (min (counter c + 1) Limit) v.val →
      Law c (.signIn session) (none,
        {c with session, generation := v, pending := false, subject := none, floor := none, history := alloc.vec.Vec.new _})
  | refreshed {cat tag} :
      Law c (.refresh cat tag) (none,
        {c with catalog := cat, loaded_etag := some tag, history := if c.loaded_etag = none ∨ c.loaded_etag = some tag then c.history else alloc.vec.Vec.new _})
  | denied {scope} : Law c (.deny scope)
      (none, {c with pending := false, history := alloc.vec.Vec.new _})

private theorem represent (n : Nat) (bound : n ≤ Limit) :
    ∃ v : alloc.vec.Vec Std.U8, Digits n v.val := by
  let k : Std.U64 := ⟨n, by unfold Limit at bound; change n < 18446744073709551616; omega⟩
  obtain ⟨v,_,h⟩ := encode k
  exact ⟨v,h⟩

theorem enabled (c : client.Client) (hc : Ready c) (input : Input) : ∃ o, Law c input o := by
  cases input with
  | refresh => exact ⟨_, .refreshed⟩
  | deny => exact ⟨_, .denied⟩
  | signIn =>
    obtain ⟨_,h⟩ := represent _ (Nat.min_le_right (counter c + 1) Limit)
    exact ⟨_, .signed h⟩
  | dispatch as p =>
    cases hs : c.catalog.service with
    | none => exact ⟨_, .noService hs⟩
    | some s =>
      by_cases empty : as.val = []
      · exact ⟨_, .empty hs empty⟩
      by_cases big : 1024 < as.val.length
      · exact ⟨_, .large hs big⟩
      have range : InRange as := ⟨empty, by omega⟩
      obtain ⟨r,_,post⟩ := validate c as
      cases r with
      | Err e => exact ⟨_, .invalid hs range post⟩
      | Ok _ =>
        rcases Nat.eq_or_lt_of_le hc.2 with eq | lt
        · exact ⟨_, .full hs range post eq⟩
        obtain ⟨_,h⟩ := represent _ lt
        exact ⟨_, .sent hs range post lt h⟩

private theorem increment {c : client.Client} {n : Std.U64} (value : n.val = counter c)
    (lt : counter c < Limit) {v : alloc.vec.Vec Std.U8} (h : Digits (counter c + 1) v.val) :
    ∃ k : Std.U64, n + (⟨1,by decide⟩ : Std.U64) = Result.ok k ∧ client.generation_bytes k = .ok v := by
  let k : Std.U64 := ⟨counter c + 1, by change _ < 18446744073709551616; unfold Limit at lt; omega⟩
  obtain ⟨w,eq,hw⟩ := encode k
  have same : w = v := Slice.val_inj (hw.unique h)
  exact ⟨k,UScalar.add_eq_ok_iff.mpr (by simp [k,value]),same ▸ eq⟩

private theorem sign_in_exact {c : client.Client} (hc : Ready c) (session : name.Text)
    {v : alloc.vec.Vec Std.U8} (h : Digits (min (counter c + 1) Limit) v.val) :
    client.Client.sign_in c session = .ok
      {c with session, generation := v, pending := false, subject := none, floor := none, history := alloc.vec.Vec.new _} := by
  obtain ⟨n,read,value⟩ := decode _ hc.1 hc.2
  simp only [client.Client.sign_in, alloc.vec.Vec.deref_eq, read, bind_ok, client.max_generation]
  split
  · rename_i lt
    have small : counter c < Limit := value ▸ (show n.val < Limit from lt)
    rw [Nat.min_eq_left small] at h
    obtain ⟨k,add,write⟩ := increment value small h
    rw [add,bind_ok,write,bind_ok]
  · rename_i ge
    have full : ¬ n.val < Limit := ge
    have := hc.2
    rw [show min (counter c + 1) Limit = counter c by omega] at h
    rw [show v = c.generation from Slice.val_inj (h.unique hc.1)]

private theorem check_exact {c as r} (h : First (Problem c as) as.val.length r) :
    client.Client.validate_anchors c as = .ok r := by
  obtain ⟨t,eq,post⟩ := validate c as
  exact first_unique post h ▸ eq

private theorem dispatch_checked {c : client.Client} {s as r} (p : context.Profile)
    (service : c.catalog.service = some s) (range : InRange as)
    (check : First (Problem c as) as.val.length r) :
    client.Client.dispatch c as p =
      (match r with
      | .Err e => .ok (.Err e,c)
      | .Ok _ => do
        let (result,c') ← client.Client.advance_generation c
        match result with
        | .Err e => pure (.Err e,c')
        | .Ok _ => pure (.Ok (⟨s,as,p,c'.floor⟩,⟨s,c'.session,c'.generation,p,c'.floor,false⟩),
            {c' with pending := true})) := by
  have floor (o : Option name.Text) :
      core.option.Option.clone name.Text.Insts.CoreCloneClone o = .ok o :=
    core.option.Option.clone_eq_self_iff.mpr (fun _ _ => textClone _)
  have bytes (v : alloc.vec.Vec Std.U8) : alloc.vec.CloneVec.clone core.clone.CloneU8 v = .ok v :=
    alloc.vec.CloneVec.clone_eq_self_iff.mpr (fun _ _ => rfl)
  have ne : alloc.vec.Vec.is_empty as = .ok false := by simp [alloc.vec.Vec.is_empty,range.1]
  have small : ¬ alloc.vec.Vec.len as > (⟨1024,by decide⟩ : Std.Usize) := Nat.not_lt_of_le range.2
  have hs : descriptor.Catalog.impl.service c.catalog = .ok (some s) := by
    simp [descriptor.Catalog.impl.service,core.option.Option.as_ref,service]
  simp only [client.Client.dispatch,hs,bind_ok,textClone,ne,Bool.false_eq_true,ite_false,
    client.max_anchors,small,alloc.vec.Vec.deref_eq,check_exact check,Primitives.branch_exact,
    floor,bytes]
  cases r with
  | Err => rfl
  | Ok =>
    cases client.Client.advance_generation c with
    | ok pair => obtain ⟨r,t⟩ := pair; cases r <;> rfl
    | _ => rfl

theorem Law.exec {c input out} (h : Law c input out) (hc : Ready c) : call c input = .ok out := by
  cases h with
  | noService hs => simp only [call, Client.dispatch_no_service _ _ _ hs,bind_ok]; rfl
  | empty hs e => simp only [call,Client.dispatch_empty_anchors _ _ _ _ hs e,bind_ok]; rfl
  | @large as p s hs big =>
    have ne : alloc.vec.Vec.is_empty as = .ok false := by
      have : as.val ≠ [] := List.ne_nil_of_length_pos (by omega)
      simp [alloc.vec.Vec.is_empty,this]
    have large : alloc.vec.Vec.len as > (⟨1024,by decide⟩ : Std.Usize) := big
    simp only [call,client.Client.dispatch,descriptor.Catalog.impl.service,core.option.Option.as_ref,
      hs,bind_ok,textClone,ne,Bool.false_eq_true,ite_false,client.max_anchors,large,ite_true]
    rfl
  | invalid hs range post =>
    simp only [call,dispatch_checked _ hs range post,bind_ok]; rfl
  | full hs range clear eq =>
    obtain ⟨n,read,value⟩ := decode _ hc.1 hc.2
    have ge : n ≥ (⟨Limit,by decide⟩ : Std.U64) := show Limit ≤ n.val by omega
    simp only [call,dispatch_checked (r := .Ok ()) _ hs range clear,
      client.Client.advance_generation,alloc.vec.Vec.deref_eq,read,bind_ok,client.max_generation,
      ge,ite_true]
    rfl
  | sent hs range clear lt h =>
    obtain ⟨n,read,value⟩ := decode _ hc.1 hc.2
    obtain ⟨k,add,write⟩ := increment value lt h
    have small : ¬ n ≥ (⟨Limit,by decide⟩ : Std.U64) := show ¬ Limit ≤ n.val by omega
    simp only [call,dispatch_checked (r := .Ok ()) _ hs range clear,
      client.Client.advance_generation,alloc.vec.Vec.deref_eq,read,bind_ok,client.max_generation,
      small,ite_false,add,write]
    rfl
  | signed h => simp only [call,sign_in_exact hc _ h,bind_ok]; rfl
  | @refreshed cat tag =>
    cases eq : c.loaded_etag with
    | none => simp [call,ClientLaws.refresh_catalog_none c cat tag eq]
    | some old =>
      by_cases same : old = tag <;>
        simp [call,ClientLaws.refresh_catalog_loaded c cat tag old eq,same]
  | denied => rfl

theorem Law.preserves {c input out} (h : Law c input out) (hc : Ready c) :
    Ready out.2 ∧ counter c ≤ counter out.2 := by
  have bound := hc.2
  cases h with
  | sent _ _ _ lt digits =>
    have val := digits.value
    unfold Ready counter
    dsimp only
    rw [val]
    exact ⟨⟨digits,lt⟩, Nat.le_succ _⟩
  | signed digits =>
    have val := digits.value
    unfold Ready counter
    dsimp only
    rw [val]
    exact ⟨⟨digits,Nat.min_le_right _ _⟩, Nat.le_min.mpr ⟨Nat.le_succ _,bound⟩⟩
  | _ => exact ⟨hc,Nat.le_refl _⟩

open History

/-- No premises on input, reachability, helper success or generation size.
The initial state and the complete trace are determined in both directions. -/
theorem client_history (cat : descriptor.Catalog) (session : name.Text) (retention : client.Retention)
    (inputs : List Input) :
    ∃ start outputs last, client.Client.new cat session retention = .ok start ∧
      start = ⟨cat,session,retention,alloc.vec.Vec.new _,false,none,none,none,alloc.vec.Vec.new _⟩ ∧
      Trace (Executes call) start inputs outputs last ∧ Ready last ∧
      ∀ os t, (Trace (Executes call) start inputs os t ↔ Trace Law start inputs os t) ∧
        (Trace Law start inputs os t ↔ os = outputs ∧ t = last) := by
  let start : client.Client :=
    ⟨cat,session,retention,alloc.vec.Vec.new _,false,none,none,none,alloc.vec.Vec.new _⟩
  have init : Ready start := ⟨Digits.zero, Nat.zero_le _⟩
  obtain ⟨os,t,h,inv,iff⟩ := compose call Law Ready enabled Law.exec
    (fun step hc => (step.preserves hc).1) start init inputs
  exact ⟨start,os,t,rfl,rfl,h,inv,iff⟩

#print axioms client_history

/-! A late response to a superseded ticket cannot complete or evict
the outstanding request. Compare the actual bytes, even across carries. -/

private theorem different_bytes (a b : Slice Std.U8) (ne : a.val ≠ b.val) :
    client.same_bytes a b = .ok false := by
  by_cases lengths : a.val.length = b.val.length
  · have run (k : Nat) (i : Std.Usize) (len : i.val + k = a.val.length)
        (same : ∀ j, j < i.val → a.val[j]? = b.val[j]?) :
        ∃ m, Runs (client.same_bytes_loop.body a b) i m (.ok false) ∧ m ≤ k + 1 := by
      induction k generalizing i with
      | zero =>
        exfalso
        apply ne
        apply List.ext_getElem lengths
        intro j ha hb
        have eq := same j (by omega)
        rw [List.getElem?_eq_getElem ha,List.getElem?_eq_getElem hb] at eq
        exact Option.some.inj eq
      | succ k ih =>
        have ha : i.val < a.val.length := by omega
        have hb : i.val < b.val.length := by omega
        have lt : i < a.len := ha
        by_cases eq : a.val[i.val] = b.val[i.val]
        · let j : Std.Usize := ⟨i.val + 1,Nat.lt_of_le_of_lt ha a.bound⟩
          have add : i + (⟨1,by decide⟩ : Std.Usize) = Result.ok j := UScalar.add_of_lt _ _ _
          have step : client.same_bytes_loop.body a b i = .ok (.cont j) := by
            simp [client.same_bytes_loop.body,lt,Slice.index_usize_of_lt a i ha,
              Slice.index_usize_of_lt b i hb,add]
            exact eq
          have next : ∀ x, x < j.val → a.val[x]? = b.val[x]? := by
            intro x hx
            by_cases e : x = i.val
            · subst x; rw [List.getElem?_eq_getElem ha,List.getElem?_eq_getElem hb]; exact congrArg some eq
            · exact same x (by dsimp [j] at hx; omega)
          obtain ⟨_,r,bound⟩ := ih j (by dsimp [j]; omega) next
          exact ⟨_,.cont step r,by omega⟩
        · exact ⟨_, .done (by simp [client.same_bytes_loop.body,lt,Slice.index_usize_of_lt a i ha,
            Slice.index_usize_of_lt b i hb]; exact fun h => False.elim (eq h)),by omega⟩
    obtain ⟨m,proof,bound⟩ := run a.val.length ⟨0,by decide⟩ (Nat.zero_add _)
      (fun _ h => False.elim (Nat.not_lt_zero _ h))
    simp only [client.same_bytes,show a.len = b.len from UScalar.val_inj lengths,
      bne_self_eq_false,Bool.false_eq_true,ite_false]
    exact proof.iterate_eq (k := UScalarTy.Usize.size - 0) (by have := a.bound; omega)
  · have diff : a.len ≠ b.len := fun h => lengths (congrArg UScalar.val h)
    simp [client.same_bytes,bne_iff_ne.mpr diff]

def Cancelled (inputs : List Input) (outputs : List Output) : Prop :=
  (∃ session, Input.signIn session ∈ inputs) ∨ (∃ scope, Input.deny scope ∈ inputs) ∨
    ∃ q ticket c, (some (core.result.Result.Ok (q,ticket)),c) ∈ outputs

private theorem no_revival {c inputs outputs last} (trace : Trace Law c inputs outputs last)
    (hc : Ready c) :
    counter c ≤ counter last ∧
    (last.pending = true → counter c = counter last → c.pending = true ∧ ¬ Cancelled inputs outputs) := by
  induction trace with
  | nil => exact ⟨Nat.le_refl _,fun h _ => ⟨h,by simp [Cancelled]⟩⟩
  | @cons s i o is os last step rest ih =>
    obtain ⟨ready,le⟩ := step.preserves hc
    obtain ⟨later,stable⟩ := ih ready
    refine ⟨Nat.le_trans le later,fun live eq => ?_⟩
    obtain ⟨pending,clean⟩ := stable live (by omega)
    have same : counter s = counter o.2 := by omega
    cases step with
    | sent _ _ _ _ digits =>
      have e := digits.value
      change counter s = _ at same
      exact False.elim (Nat.ne_of_lt (Nat.lt_succ_self _) (same.trans e))
    | signed | denied => cases pending
    | _ => exact ⟨pending,by simpa [Cancelled] using clean⟩

theorem stale_receive (c : client.Client) (t : client.Ticket) (response : context.Response)
    (now : freshness.Timestamp) (stale : c.pending = false ∨ t.generation.val ≠ c.generation.val) :
    client.Client.receive c t response now =
      .ok (⟨false,false,.None,⟨0,by decide⟩⟩,c) := by
  have expired : client.Client.current_ticket c {t with consumed := true} = .ok false := by
    cases hp : c.pending with
    | false => simp [client.Client.current_ticket,hp]
    | true =>
      have ne := stale.resolve_left (by simp [hp])
      simp only [client.Client.current_ticket,hp,ite_true,core.cmp.PartialEq.ne.trait_default,
        textEquality t.session c.session,bind_ok,alloc.vec.Vec.deref_eq,different_bytes _ _ ne,
        Bool.false_eq_true,ite_false]
      cases decide (t.session = c.session) <;> rfl
  simp only [client.Client.receive,expired,bind_ok,Bool.false_eq_true,ite_false,ite_self]

/-- A successful dispatch issues a ticket. Any later successful dispatch,
sign-in or authoritative denial invalidates it for every response, even
after an arbitrary further history, including at maximum generation. -/
theorem cancelled_receive {c as p q ticket next inputs outputs last}
    (hc : Ready c) (issued : client.Client.dispatch c as p = .ok (.Ok (q,ticket),next))
    (trace : Trace (Executes call) next inputs outputs last)
    (cancelled : Cancelled inputs outputs) (response : context.Response) (now : freshness.Timestamp) :
    client.Client.receive last ticket response now =
      .ok (⟨false,false,.None,⟨0,by decide⟩⟩,last) := by
  obtain ⟨out,law⟩ := enabled c hc (.dispatch as p)
  have eq := law.exec hc
  simp only [call,issued,bind_ok] at eq
  have same : (some (core.result.Result.Ok (q,ticket)),next) = out := Result.ok.inj eq
  subst out
  have ready := (law.preserves hc).1
  have gen : ticket.generation = next.generation := by cases law; rfl
  obtain ⟨_,_,_,_,exactly⟩ := compose call Law Ready enabled Law.exec
    (fun step h => (step.preserves h).1) next ready inputs
  have stable := (no_revival ((exactly _ _).1.mp trace) ready).2
  apply stale_receive
  cases hp : last.pending with
  | false => exact .inl rfl
  | true =>
    refine .inr fun he => ?_
    rw [gen] at he
    exact (stable hp (by unfold counter; rw [he])).2 cancelled

#print axioms cancelled_receive

/-- Compose both sides of the issue point, starting at the public constructor.
The premises record the observed calls and the intervening cancellation.
In particular the host owes no generation or ticket invariant. -/
theorem late_reply {cat session retention start before prior c as p q ticket next inputs outputs last}
    (init : client.Client.new cat session retention = .ok start)
    (prefixTrace : Trace (Executes call) start before prior c)
    (issued : client.Client.dispatch c as p = .ok (.Ok (q,ticket),next))
    (suffixTrace : Trace (Executes call) next inputs outputs last)
    (cancelled : Cancelled inputs outputs) (response : context.Response) (now : freshness.Timestamp) :
    client.Client.receive last ticket response now =
      .ok (⟨false,false,.None,⟨0,by decide⟩⟩,last) := by
  obtain ⟨s,_,_,new,_,_,ready,exactly⟩ := client_history cat session retention before
  have same := Result.ok.inj (new.symm.trans init)
  rw [same] at exactly
  have law := (exactly _ _).1.mp prefixTrace
  have eq := ((exactly _ _).2.mp law).2
  exact cancelled_receive (eq.symm ▸ ready) issued suffixTrace cancelled response now

#print axioms late_reply

/-- An unconditional public scenario. A fetch is attempted between arbitrary
histories. The host then reports an authoritative denial, may run any
further calls, and delivers the old response if a ticket was issued.
The denial can concern any scope. Even a subsequent successful fetch
cannot let the old reply replace the new pending request. -/
theorem denial_history (cat : descriptor.Catalog) (session : name.Text) (retention : client.Retention)
    (before : List Input) (anchors : Anchors) (maximum : context.Profile)
    (intervening : List Input) (scope : Option name.Name) (after : List Input)
    (response : context.Response) (now : freshness.Timestamp) :
    ∃ start prior c reply next middle current cleared later last,
      client.Client.new cat session retention = .ok start ∧
      Trace (Executes call) start before prior c ∧ Trace Law start before prior c ∧
      client.Client.dispatch c anchors maximum = .ok (reply,next) ∧
      (∀ r t, client.Client.dispatch c anchors maximum = .ok (r,t) ↔
        Law c (.dispatch anchors maximum) (some r,t)) ∧
      Trace (Executes call) next intervening middle current ∧ Trace Law next intervening middle current ∧
      client.Client.note_authoritative_denial current scope = .ok cleared ∧
      cleared = {current with pending := false,history := alloc.vec.Vec.new _} ∧
      Trace (Executes call) cleared after later last ∧ Trace Law cleared after later last ∧ Ready last ∧
      match reply with
      | .Err _ => next = c
      | .Ok (_,ticket) => client.Client.receive last ticket response now =
          .ok (⟨false,false,.None,⟨0,by decide⟩⟩,last) := by
  obtain ⟨start,prior,c,init,_,pre,hc,exactPre⟩ := client_history cat session retention before
  obtain ⟨⟨opt,next⟩,law⟩ := enabled c hc (.dispatch anchors maximum)
  have run := law.exec hc
  have actual : ∃ r, client.Client.dispatch c anchors maximum = .ok (r,next) ∧ opt = some r := by
    simp only [call] at run
    cases eq : client.Client.dispatch c anchors maximum with
    | ok pair =>
      obtain ⟨r,t⟩ := pair
      rw [eq,bind_ok] at run
      change Result.ok (some r,t) = Result.ok (opt,next) at run
      cases Result.ok.inj run
      exact ⟨r,rfl,rfl⟩
    | _ => rw [eq] at run; cases run
  obtain ⟨reply,dispatch,rfl⟩ := actual
  have exactDispatch : ∀ r t, client.Client.dispatch c anchors maximum = .ok (r,t) ↔
      Law c (.dispatch anchors maximum) (some r,t) := by
    intro r t
    rw [dispatch]
    constructor
    · intro eq; cases Result.ok.inj eq; exact law
    · intro valid
      have eq := Result.ok.inj (run.symm.trans (valid.exec hc))
      cases eq
      rfl
  have hn : Ready next := (law.preserves hc).1
  obtain ⟨middle,current,mid,hm,exactMid⟩ := compose call Law Ready enabled Law.exec
    (fun step h => (step.preserves h).1) next hn intervening
  let cleared := {current with pending := false,history := alloc.vec.Vec.new _}
  have clearedReady : Ready cleared := hm
  obtain ⟨later,last,post,hl,exactPost⟩ := compose call Law Ready enabled Law.exec
    (fun step h => (step.preserves h).1) cleared clearedReady after
  refine ⟨start,prior,c,reply,next,middle,current,cleared,later,last,init,pre,
    (exactPre _ _).1.mp pre,dispatch,exactDispatch,mid,(exactMid _ _).1.mp mid,
    rfl,rfl,post,(exactPost _ _).1.mp post,hl,?_⟩
  cases reply with
  | Err => cases law <;> rfl
  | Ok pair =>
    obtain ⟨q,ticket⟩ := pair
    have tail : Trace (Executes call) current (.deny scope :: after) ((none,cleared) :: later) last :=
      .cons rfl post
    exact cancelled_receive hc dispatch (mid.append tail)
      (.inr (.inl ⟨scope, List.mem_append_right _ (List.mem_cons_self ..)⟩)) response now

#print axioms denial_history
end AuthzProof.ClientHistory
