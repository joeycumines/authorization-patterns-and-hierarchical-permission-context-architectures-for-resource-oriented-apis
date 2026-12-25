module
public import AuthzProof.ProtoJsonRowUpdates
public import AuthzProof.ProtoJsonTaskKinds
public import AuthzProof.ProtoJsonLookups
public import AuthzProof.ProtoJsonAny
public import AuthzProof.JsonClock
public import AuthzProof.JsonMask
public import AuthzProof.JsonOverflow

/-! What each well-known type's JSON form means: the fields it stands for, or its refusal. The decoder adds
    exactly those fields to the task's row. -/

@[expose] public section
open Aeneas.Bounded authz Std.Do

set_option linter.deprecated.syntax false

namespace AuthzProof.ProtoJson
open Triple RequestTree JsonDigits JsonDecimal JsonClock JsonMask

/-! ## Fields to add -/

structure Synthetic where
  name : Str
  values : List request.Value
  populated : Bool

def AddsOne (row : Nat) (f : Synthetic) (rows out : List request.Row) : Prop :=
  ∃ before after, rows[row]? = some before ∧ WritesSynthetic before f.name f.values f.populated after ∧
    out = rows.set row after

theorem AddsOne.unique {row f rows a b} (h : AddsOne row f rows a) (h' : AddsOne row f rows b) : a = b := by
  obtain ⟨_, _, read, wrote, rfl⟩ := h
  obtain ⟨_, _, read', wrote', rfl⟩ := h'
  cases read.symm.trans read'
  rw [wrote.unique wrote']

/-- Fields are added in the order listed. -/
inductive Adds (row : Nat) : List Synthetic → List request.Row → List request.Row → Prop
  | none {rows} : Adds row [] rows rows
  | more {f fs rows mid out} (one : AddsOne row f rows mid) (rest : Adds row fs mid out) : Adds row (f :: fs) rows out

theorem Adds.unique {row fs rows a b} (h : Adds row fs rows a) (h' : Adds row fs rows b) : a = b := by
  induction h generalizing b with
  | none => cases h'; rfl
  | more one _ ih =>
    cases h' with
    | more one' rest' => cases one.unique one'; exact ih rest'

/-! ## The meaning of each type -/

def SecondsName : Str := Str.ofBytes [115, 101, 99, 111, 110, 100, 115]
def NanosName : Str := Str.ofBytes [110, 97, 110, 111, 115]
def PathsName : Str := Str.ofBytes [112, 97, 116, 104, 115]
def ValuesName : Str := Str.ofBytes [118, 97, 108, 117, 101, 115]
def FieldsName : Str := Str.ofBytes [102, 105, 101, 108, 100, 115]
def TypeUrlName : Str := Str.ofBytes [116, 121, 112, 101, 95, 117, 114, 108]
def ContentsName : Str := Str.ofBytes [118, 97, 108, 117, 101]
def EmptyName : Str :=
  Str.ofBytes [103, 111, 111, 103, 108, 101, 46, 112, 114, 111, 116, 111, 98, 117, 102, 46, 69, 109, 112, 116, 121]

def one : Std.U64 := ⟨1, by decide⟩

/-- An `int64` number of seconds and an `int32` number of nanoseconds, as protobuf words. -/
structure Instant (secs ns : Int) (fields : List Synthetic) : Prop where
  shape : ∃ s n : Std.U64, (s.val : Int) = secs % 2 ^ 64 ∧ (n.val : Int) = ns % 2 ^ 32 ∧
    fields = [⟨SecondsName, [.Word s], decide (secs ≠ 0)⟩, ⟨NanosName, [.Word n], decide (ns ≠ 0)⟩]

theorem Instant.unique {secs ns a b} (h : Instant secs ns a) (h' : Instant secs ns b) : a = b := by
  obtain ⟨s, n, hs, hn, rfl⟩ := h
  obtain ⟨s', n', hs', hn', rfl⟩ := h'
  have : s = s' := UScalar.val_inj (by omega)
  have : n = n' := UScalar.val_inj (by omega)
  subst_vars
  rfl

/-- What an `Any` holds beside its type. It is not read, so any member at all counts as written. -/
def Contents (entries : List Member) : List Synthetic := if 1 < entries.length then [⟨ContentsName, [.Word one], true⟩] else []

/-- The target of an `Any`: the named type is declared, and an `Empty` carries nothing else. -/
inductive AnyMeans (schema : descriptor.schema.Schema) (entries : List Member) (url : Str) :
    Answer (List Synthetic) wire.DecodeError → Prop
  | unnamed (none : ¬ ∃ name, TypeName url name ∧ Utf8Valid name.bytes.val) :
      AnyMeans schema entries url (.Err .Malformed)
  | unknown {name e} (named : TypeName url name) (text : Utf8Valid name.bytes.val)
      (type : ResolvesMessage schema name (.Err e)) : AnyMeans schema entries url (.Err e)
  | extra {name i} (named : TypeName url name) (text : Utf8Valid name.bytes.val)
      (type : ResolvesMessage schema name (.Ok i)) (empty : name = EmptyName) (more : entries.length ≠ 1) :
      AnyMeans schema entries url (.Err .Malformed)
  | named {name i} {bytes : alloc.vec.Vec Std.U8} (named : TypeName url name) (text : Utf8Valid name.bytes.val)
      (type : ResolvesMessage schema name (.Ok i)) (fits : name = EmptyName → entries.length = 1)
      (same : bytes.val = url.bytes.val) :
      AnyMeans schema entries url (.Ok (⟨TypeUrlName, [.Bytes bytes], true⟩ :: Contents entries))

theorem AnyMeans.unique {schema entries url a b} (h : AnyMeans schema entries url a)
    (h' : AnyMeans schema entries url b) : a = b := by
  have name {x y} (p : TypeName url x) (q : TypeName url y) : x = y := p.unique q
  cases h <;> cases h' <;>
    grind [→ ResolvesMessage.unique]

/-- The meaning of the types that stand for a fixed list of fields. -/
inductive SpecialMeans (schema : descriptor.schema.Schema) (doc : json.Document) :
    request.json.Wkt → json.Value → Answer (List Synthetic) wire.DecodeError → Prop
  | notText {k v} (kind : k = .Timestamp ∨ k = .Duration ∨ k = .FieldMask) (wrong : ∀ s, v ≠ .String s) :
      SpecialMeans schema doc k v (.Err .Malformed)
  | timestamp {s secs ns fields} (read : Timestamp s.bytes.val secs ns) (stands : Instant secs ns fields) :
      SpecialMeans schema doc .Timestamp (.String s) (.Ok fields)
  | noTimestamp {s} (none : ¬ ∃ secs ns, Timestamp s.bytes.val secs ns) :
      SpecialMeans schema doc .Timestamp (.String s) (.Err .Malformed)
  | duration {s secs ns fields} (read : Duration s.bytes.val secs ns) (stands : Instant secs ns fields) :
      SpecialMeans schema doc .Duration (.String s) (.Ok fields)
  | noDuration {s} (none : ¬ ∃ secs ns, Duration s.bytes.val secs ns) :
      SpecialMeans schema doc .Duration (.String s) (.Err .Malformed)
  | mask {s paths} (read : Mask s.bytes.val (.Ok paths)) :
      SpecialMeans schema doc .FieldMask (.String s)
        (.Ok [⟨PathsName, paths.map .Bytes, decide (paths ≠ [])⟩])
  | badMask {s e} (read : Mask s.bytes.val (.Err e)) : SpecialMeans schema doc .FieldMask (.String s) (.Err e)
  | any {entries i url r} (type : TypeMember doc entries.val i) (node : doc.nodes.val[i.val]? = some (.String url))
      (means : AnyMeans schema entries.val url r) : SpecialMeans schema doc .Any (.Object entries) r
  /-- With no members at all it holds nothing, as an empty binary message does. -/
  | emptyAny {entries : alloc.vec.Vec Member} (empty : entries.val = []) :
      SpecialMeans schema doc .Any (.Object entries) (.Ok [])
  | untypedAny {entries : alloc.vec.Vec Member} (some : entries.val ≠ [])
      (none : ¬ ∃ i, TypeMember doc entries.val i) :
      SpecialMeans schema doc .Any (.Object entries) (.Err .Malformed)
  | notAny {v} (wrong : ∀ entries, v ≠ .Object entries) : SpecialMeans schema doc .Any v (.Err .Malformed)
  /-- A list or a struct has a row of its own instead. -/
  | value {v name} (plain : ¬ ∃ inner some, Holds v inner some) (arm : ValueArm v name) (finite : ∀ raw, v = .Number raw → ¬ JsonOverflow.Overflows raw.val) :
      SpecialMeans schema doc .Value v (.Ok [⟨name, [.Word one], true⟩])
  | infinite {raw} (over : JsonOverflow.Overflows raw.val) :
      SpecialMeans schema doc .Value (.Number raw) (.Err .Malformed)
  /-- Only whether there are members matters: no guard can name one. -/
  | list {items : alloc.vec.Vec Std.Usize} : SpecialMeans schema doc .ListValue (.Array items)
      (.Ok [⟨ValuesName, [.Word one], decide (items.val ≠ [])⟩])
  | notList {v} (wrong : ∀ items, v ≠ .Array items) : SpecialMeans schema doc .ListValue v (.Err .Malformed)
  | struct {entries : alloc.vec.Vec Member} : SpecialMeans schema doc .Struct (.Object entries)
      (.Ok [⟨FieldsName, [.Word one], decide (entries.val ≠ [])⟩])
  | notStruct {v} (wrong : ∀ entries, v ≠ .Object entries) : SpecialMeans schema doc .Struct v (.Err .Malformed)

theorem ValueArm.unique {v a b} (h : ValueArm v a) (h' : ValueArm v b) : a = b := by
  cases h <;> cases h' <;> rfl

set_option maxHeartbeats 2000000 in
theorem SpecialMeans.unique {schema doc k v a b} (h : SpecialMeans schema doc k v a)
    (h' : SpecialMeans schema doc k v b) : a = b := by
  have stamps {l s n s' n'} (p : Timestamp l s n) (q : Timestamp l s' n') : s = s' ∧ n = n' := p.unique q
  have spans {l s n s' n'} (p : Duration l s n) (q : Duration l s' n') : s = s' ∧ n = n' := p.unique q
  have masks {l x y} (p : Mask l x) (q : Mask l y) : x = y := p.unique q
  cases h <;> cases h' <;> first
    | rfl
    | (exfalso; simp_all; done)
    | grind [→ Instant.unique, → TypeMember.filled, → TypeMember.unique, → AnyMeans.unique, → ValueArm.unique]

/-! ## The decoder -/

/-- The value of a synthetic list, written with the generated push. -/
theorem vec_one (v : request.Value) : ⦃⌜True⌝⦄ alloc.vec.Vec.push (alloc.vec.Vec.new request.Value) v
    ⦃⇓? w => ⌜w.val = [v]⌝⦄ := by simpa using push_any (alloc.vec.Vec.new request.Value) v

theorem pcut {α β : Type} {x : Aeneas.Bounded.Result α} {f : α → Aeneas.Bounded.Result β} {R : β → Prop}
    (Q : α → Prop) (one : ⦃⌜True⌝⦄ x ⦃⇓? a => ⌜Q a⌝⦄)
    (rest : ∀ a, Q a → ⦃⌜True⌝⦄ f a ⦃⇓? b => ⌜R b⌝⦄) : ⦃⌜True⌝⦄ (x >>= f) ⦃⇓? b => ⌜R b⌝⦄ := by
  refine partial_iff.mpr fun _ b run => ?_
  cases x with
  | ok a => exact partial_iff.mp (rest a (partial_iff.mp one trivial a rfl)) trivial b run
  | fail e => cases run
  | exhausted => cases run

theorem finish {β : Type} {R : β → Prop} {b : β} (h : R b) :
    ⦃⌜True⌝⦄ (Aeneas.Bounded.Result.ok b) ⦃⇓? r => ⌜R r⌝⦄ :=
  partial_iff.mpr fun _ _ e => Result.ok.inj e ▸ h

/-- Borrow the task's row, add one field to it and put it back. -/
macro "add_one " law:ident " with " vals:ident " as " back:ident out:ident added:ident : tactic => `(tactic| (
  refine pcut _ (index_mut_any _ _) fun ⟨before, $back⟩ ⟨read, set⟩ => ?_
  refine pcut _ ($law before _ _ _) fun $out wrote => ?_
  rw [$vals:ident] at wrote
  have $added : AddsOne _ ⟨_, _, _⟩ _ _ := ⟨before, $out, read, wrote, set $out⟩
  clear read set wrote))

/-- What a task returns when its value stands for `r`. -/
def Added (row : Nat) (rows : alloc.vec.Vec request.Row) (work : alloc.vec.Vec request.json.Task)
    (r : Answer (List Synthetic) wire.DecodeError)
    (o : Answer Unit wire.DecodeError × alloc.vec.Vec request.Row × alloc.vec.Vec request.json.Task) : Prop :=
  match r, o.1 with
  | .Err e, .Err e' => e = e'
  | .Ok fields, .Ok _ => Adds row fields rows.val o.2.1.val ∧ o.2.2 = work
  | _, _ => False

theorem words (secs ns : Std.I64) :
    ((IScalar.hcast .U64 secs).val : Int) = secs.val % 2 ^ 64 ∧
    ((UScalar.cast .U64 (IScalar.hcast .U32 ns)).val : Int) = ns.val % 2 ^ 32 := by
  have a : UScalarTy.U64.size = 2 ^ 64 := by decide
  have b : UScalarTy.U32.size = 2 ^ 32 := by decide
  simp only [IScalar.hcast, UScalar.cast, UScalar.wrap, a, b]
  constructor <;> omega

theorem nonzero (x : Std.I64) : (x != (⟨0, by decide⟩ : Std.I64)) = decide (x.val ≠ 0) := by
  have : x = (⟨0, by decide⟩ : Std.I64) ↔ x.val = 0 :=
    ⟨fun e => congrArg IScalar.val e, fun e => by cases x; cases e; rfl⟩
  by_cases h : x.val = 0 <;> simp [this, h]

theorem mask_values (paths : List (alloc.vec.Vec Std.U8)) :
    ⦃⌜True⌝⦄ request.json.decode_task_loop ⟨paths⟩ (alloc.vec.Vec.new request.Value)
    ⦃⇓? o => ⌜o.val = paths.map .Bytes⌝⦄ :=
  loop_partial
    (body := fun t : core.slice.iter.Iter (alloc.vec.Vec Std.U8) × alloc.vec.Vec request.Value =>
      request.json.decode_task_loop.body t.1 t.2)
    (fun t => t.2.val ++ t.1.remaining.map .Bytes = paths.map .Bytes) (fun o => o.val = paths.map .Bytes)
    (by
      rintro ⟨⟨left⟩, vs⟩ inv
      dsimp only at inv ⊢
      unfold request.json.decode_task_loop.body
      simp only [show ∀ v : alloc.vec.Vec Std.U8, alloc.vec.CloneVec.clone core.clone.CloneU8 v = .ok v from
        fun _ => alloc.vec.CloneVec.clone_eq_self_iff.mpr fun _ _ => rfl]
      returned <;> grind)
    (⟨paths⟩, alloc.vec.Vec.new _) (by simp)

/-- A fraction of a second is less than a second. -/
theorem nanos_small {l : List Std.U8} {n : Int} (h : Nanos l n) : 0 ≤ n ∧ n < 1000000000 := by
  obtain ⟨_, short, digits, rfl⟩ := h
  have less := Nat.mul_lt_mul_of_pos_right (number_lt digits) (Nat.pow_pos (n := 9 - l.length) (show 0 < 10 by decide))
  rw [← Nat.pow_add, Nat.add_sub_cancel' short] at less
  omega

theorem timestamp_small {raw : List Std.U8} {secs ns : Int} (h : Timestamp raw secs ns) :
    (-2 ^ 63 ≤ secs ∧ secs < 2 ^ 63) ∧ -2 ^ 63 ≤ ns ∧ ns < 2 ^ 63 := by
  obtain ⟨_, _, _, sub, _, _, low, high⟩ := h
  refine ⟨by omega, ?_⟩
  cases sub with
  | none _ => omega
  | digits _ value => have := nanos_small value; omega

theorem duration_small {raw : List Std.U8} {secs ns : Int} (h : Duration raw secs ns) :
    (-2 ^ 63 ≤ secs ∧ secs < 2 ^ 63) ∧ -2 ^ 63 ≤ ns ∧ ns < 2 ^ 63 := by
  obtain ⟨_, _, _, s, n, ⟨_, _, whole⟩, _, tail, signed⟩ := h
  have : 0 ≤ n ∧ n < 1000000000 := by
    rcases tail with ⟨_, rfl⟩ | ⟨_, h⟩
    · omega
    · exact nanos_small h
  omega

/-- Seconds and nanoseconds that fit are held by machine integers. -/
theorem held {secs ns : Int} (h : (-2 ^ 63 ≤ secs ∧ secs < 2 ^ 63) ∧ -2 ^ 63 ≤ ns ∧ ns < 2 ^ 63) :
    ∃ p : Std.I64 × Std.I64, p.1.val = secs ∧ p.2.val = ns :=
  ⟨(⟨secs, by have := i64_half; omega⟩, ⟨ns, by have := i64_half; omega⟩), rfl, rfl⟩

theorem instant_sound {schema doc k v} {rows : alloc.vec.Vec request.Row}
    {work : alloc.vec.Vec request.json.Task} {row : Std.Usize} (secs ns : Std.I64)
    (means : ∀ fields, Instant secs.val ns.val fields → SpecialMeans schema doc k v (.Ok fields)) :
    ⦃⌜True⌝⦄ (do
        let i ← lift (IScalar.hcast .U64 secs)
        let sv ← alloc.vec.Vec.push (alloc.vec.Vec.new request.Value) (request.Value.Word i)
        let (r1, index_mut_back) ← alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice request.Row) rows row
        let r2 ← request.json.push_synthetic_field r1 (Str.ofBytes [115, 101, 99, 111, 110, 100, 115]) sv (secs != (⟨0, by decide⟩ : Std.I64))
        let i1 ← lift (IScalar.hcast .U32 ns)
        let i2 ← lift (UScalar.cast .U64 i1)
        let nv ← alloc.vec.Vec.push (alloc.vec.Vec.new request.Value) (request.Value.Word i2)
        let rows1 := index_mut_back r2
        let (r3, index_mut_back1) ← alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice request.Row) rows1 row
        let r4 ← request.json.push_synthetic_field r3 (Str.ofBytes [110, 97, 110, 111, 115]) nv (ns != (⟨0, by decide⟩ : Std.I64))
        let rows2 := index_mut_back1 r4
        Aeneas.Bounded.Result.ok ((.Ok () : Answer Unit wire.DecodeError), rows2, work))
    ⦃⇓? o => ⌜∃ r, SpecialMeans schema doc k v r ∧ Added row.val rows work r o⌝⦄ := by
  obtain ⟨wide, narrow⟩ := words secs ns
  rw [nonzero, nonzero]
  refine pcut (fun i => i = IScalar.hcast .U64 secs) (finish rfl) fun i hi => ?_
  subst hi
  refine pcut _ (vec_one _) fun sv hs => ?_
  add_one push_synthetic_sound with hs as back r2 first
  refine pcut (fun i => i = IScalar.hcast .U32 ns) (finish rfl) fun i hi => ?_
  subst hi
  refine pcut (fun i => i = UScalar.cast .U64 (IScalar.hcast .U32 ns)) (finish rfl) fun i hi => ?_
  subst hi
  refine pcut _ (vec_one _) fun nv hn => ?_
  add_one push_synthetic_sound with hn as back1 r4 second
  exact finish ⟨_, means _ ⟨_, _, wide, narrow, rfl⟩, .more first (.more second .none), rfl⟩

theorem any_store {schema doc v} {rows : alloc.vec.Vec request.Row} {entries : alloc.vec.Vec Member}
    {work : alloc.vec.Vec request.json.Task} {row : Std.Usize} {url : Str}
    (means : ∀ bytes : alloc.vec.Vec Std.U8, bytes.val = url.bytes.val →
      SpecialMeans schema doc .Any v (.Ok (⟨TypeUrlName, [.Bytes bytes], true⟩ :: Contents entries.val))) :
    ⦃⌜True⌝⦄ (do
      let v2 ← alloc.slice.Slice.to_vec core.clone.CloneU8 url.bytes
      let tv ← alloc.vec.Vec.push (alloc.vec.Vec.new request.Value) (request.Value.Bytes v2)
      let (r3, index_mut_back) ← alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice request.Row) rows row
      let r4 ← request.json.push_synthetic_field r3 (Str.ofBytes [116, 121, 112, 101, 95, 117, 114, 108]) tv true
      let i := alloc.vec.Vec.len entries
      if i > (⟨1, by decide⟩ : Std.Usize)
      then
        let cv ← alloc.vec.Vec.push (alloc.vec.Vec.new request.Value) (request.Value.Word (⟨1, by decide⟩ : Std.U64))
        let rows1 := index_mut_back r4
        let (r5, index_mut_back1) ← alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice request.Row) rows1 row
        let r6 ← request.json.push_synthetic_field r5 (Str.ofBytes [118, 97, 108, 117, 101]) cv true
        let rows2 := index_mut_back1 r6
        Aeneas.Bounded.Result.ok ((.Ok () : Answer Unit wire.DecodeError), rows2, work)
      else
        let rows1 := index_mut_back r4
        Aeneas.Bounded.Result.ok ((.Ok () : Answer Unit wire.DecodeError), rows1, work))
    ⦃⇓? o => ⌜∃ r, SpecialMeans schema doc .Any v r ∧ Added row.val rows work r o⌝⦄ := by
  refine pcut (fun b => b = url.bytes) (by returned) fun b hb => ?_
  subst hb
  refine pcut _ (vec_one _) fun tv ht => ?_
  add_one push_synthetic_sound with ht as back r2 added
  have more : alloc.vec.Vec.len entries > (⟨1, by decide⟩ : Std.Usize) ↔ 1 < entries.val.length := by
    change (⟨1, by decide⟩ : Std.Usize).val < (alloc.vec.Vec.len entries).val ↔ _; simp
  have means := means _ rfl
  unfold Contents at means
  by_cases contents : 1 < entries.val.length
  · rw [ite_eq_left (more.mpr contents)]
    rw [ite_eq_left contents] at means
    refine pcut _ (vec_one _) fun cv hc => ?_
    add_one push_synthetic_sound with hc as back1 r4 second
    exact finish ⟨_, means, .more added (.more second .none), rfl⟩
  · rw [ite_eq_right fun h => contents (more.mp h)]
    rw [ite_eq_right contents] at means
    exact finish ⟨_, means, .more added .none, rfl⟩

/-- A container stores one mark, and says whether it has members. -/
theorem container_store {schema doc k v name} {α : Type} {rows : alloc.vec.Vec request.Row}
    {work : alloc.vec.Vec request.json.Task} {row : Std.Usize} (members : alloc.vec.Vec α)
    (means : SpecialMeans schema doc k v (.Ok [⟨name, [.Word one], decide (members.val ≠ [])⟩])) :
    ⦃⌜True⌝⦄ (do
      let (r, index_mut_back) ← alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice request.Row) rows row
      let b ← alloc.vec.Vec.is_empty members
      let r1 ← request.json.push_container_field r name (Bool.not b)
      let rows1 := index_mut_back r1
      Aeneas.Bounded.Result.ok ((.Ok () : Answer Unit wire.DecodeError), rows1, work))
    ⦃⇓? o => ⌜∃ r, SpecialMeans schema doc k v r ∧ Added row.val rows work r o⌝⦄ := by
  refine pcut _ (index_mut_any _ _) fun ⟨before, back⟩ ⟨read, set⟩ => ?_
  refine pcut (fun b => b = decide (members.val = [])) (by returned; cases members.val <;> rfl) fun b hb => ?_
  have pop : Bool.not b = decide (members.val ≠ []) := by rw [hb]; cases members.val <;> simp
  simp only [pop, request.json.push_container_field, bind_assoc]
  refine pcut _ (vec_one _) fun mark hm => ?_
  refine pcut _ (push_synthetic_sound before _ _ _) fun out wrote => ?_
  rw [hm] at wrote
  have added : AddsOne _ ⟨_, _, _⟩ _ _ := ⟨before, out, read, wrote, set out⟩
  exact finish ⟨_, means, .more added .none, rfl⟩

private theorem node_read {α : Type} {v : alloc.vec.Vec α} {i : Std.Usize} {x : α}
    (read : v.val[i.val]? = some x) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice α) v i = .ok x := by
  obtain ⟨other, run, found⟩ := total (vec_index_spec v i) (List.getElem?_eq_some_iff.mp read).1
  exact run.trans (congrArg Result.ok (Option.some.inj (found.symm.trans read)))

/-- A value short enough to be read: no longer than twice the largest accepted text. -/
def Light (doc : json.Document) : Prop := ∀ v ∈ doc.nodes.val, JsonParse.own v ≤ 8388608

set_option maxHeartbeats 4000000 in
theorem special_sound (schema : descriptor.schema.Schema) [NameTables.Indexed schema] (doc : json.Document) (method : descriptor.Method)
    (rows : alloc.vec.Vec request.Row) (work : alloc.vec.Vec request.json.Task) (t : request.json.Task)
    (msg : descriptor.schema.Message) (v : json.Value) (k : request.json.Wkt)
    (message : schema.messages.val[t.message_idx.val]? = some msg)
    (node : doc.nodes.val[t.node_idx.val]? = some v) (kind : request.json.classify_wkt msg.name = .ok k)
    (special : k ≠ .Wrapper ∧ k ≠ .Ordinary) (flat : k = .Value → ¬ ∃ inner some, Holds v inner some) (grounded : JsonParse.Grounded doc.nodes.val) (light : Light doc) :
    ⦃⌜True⌝⦄ request.json.decode_task schema method doc rows work t
    ⦃⇓? o => ⌜∃ r, SpecialMeans schema doc k v r ∧ Added t.row_idx.val rows work r o⌝⦄ := by
  have own := light v (List.mem_of_getElem? node)
  unfold request.json.decode_task
  simp only [node_read message, bind_ok, node_read node, kind]
  have refuse {e} (h : SpecialMeans schema doc k v (.Err e)) :
      ⦃⌜True⌝⦄ (Aeneas.Bounded.Result.ok ((.Err e : Answer Unit wire.DecodeError), rows, work))
      ⦃⇓? o => ⌜∃ r, SpecialMeans schema doc k v r ∧ Added t.row_idx.val rows work r o⌝⦄ :=
    finish ⟨_, h, rfl⟩
  cases k with
  | Wrapper => exact (special.1 rfl).elim
  | Ordinary => exact (special.2 rfl).elim
  | ListValue =>
    cases v with
    | Array items => exact container_store items .list
    | _ => exact refuse (.notList (by intro _ e; cases e))
  | Struct =>
    cases v with
    | Object items => exact container_store items .struct
    | _ => exact refuse (.notStruct (by intro _ e; cases e))
  | Timestamp =>
    cases v with
    | String s =>
      refine pcut (fun b => b = s.bytes) (finish rfl) fun b hb => ?_
      subst hb
      refine pcut _ (weaken (timestamp_exact s.bytes) (by simp [JsonParse.own] at own; omega)) fun r read => ?_
      cases read with
      | malformed none => exact refuse (.noTimestamp fun ⟨a, b, h⟩ => by
          obtain ⟨p, rfl, rfl⟩ := held (timestamp_small h)
          exact none ⟨p, h⟩)
      | @value p h =>
        obtain ⟨secs, ns⟩ := p
        exact instant_sound secs ns fun fields stands => .timestamp h stands
    | _ => exact refuse (.notText (.inl rfl) (by intro _ e; cases e))
  | Duration =>
    cases v with
    | String s =>
      refine pcut (fun b => b = s.bytes) (finish rfl) fun b hb => ?_
      subst hb
      refine pcut _ (weaken (duration_exact s.bytes) (by simp [JsonParse.own] at own; omega)) fun r read => ?_
      cases read with
      | malformed none => exact refuse (.noDuration fun ⟨a, b, h⟩ => by
          obtain ⟨p, rfl, rfl⟩ := held (duration_small h)
          exact none ⟨p, h⟩)
      | @value p h =>
        obtain ⟨secs, ns⟩ := p
        exact instant_sound secs ns fun fields stands => .duration h stands
    | _ => exact refuse (.notText (.inr (.inl rfl)) (by intro _ e; cases e))
  | FieldMask =>
    cases v with
    | String s =>
      refine pcut (fun b => b = s.bytes) (finish rfl) fun b hb => ?_
      subst hb
      refine pcut _ (weaken (mask_exact s.bytes) (by simp [JsonParse.own] at own; omega)) fun r read => ?_
      cases r with
      | Err e => exact refuse (.badMask read)
      | Ok paths =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
        refine pcut (fun it => it = ⟨paths.val⟩) (finish rfl) fun it hit => ?_
        subst hit
        refine pcut _ (mask_values paths.val) fun pv hpv => ?_
        refine pcut (fun b => b = decide (pv.val = [])) (by returned; cases pv.val <;> rfl) fun b hb => ?_
        have pop : Bool.not b = decide (paths.val ≠ []) := by rw [hb, hpv]; cases paths.val <;> simp
        rw [pop]
        add_one push_synthetic_sound with hpv as back r2 added
        exact finish ⟨_, .mask read, .more added .none, rfl⟩
    | _ => exact refuse (.notText (.inr (.inr rfl)) (by intro _ e; cases e))
  | Any =>
    cases v with
    | Object entries =>
      have inside : ∀ e ∈ entries.val, e.2.val < doc.nodes.val.length := fun e h =>
        Nat.lt_trans (grounded _ _ node e.2.val (List.mem_map_of_mem h)) (List.getElem?_eq_some_iff.mp node).1
      refine pcut (fun b => b = decide (entries.val = [])) (by returned; cases entries.val <;> rfl) fun b hb => ?_
      subst hb
      by_cases empty : entries.val = []
      · rw [ite_eq_left (decide_eq_true empty)]
        exact finish ⟨_, .emptyAny empty, .none, rfl⟩
      rw [ite_eq_right fun h => empty (of_decide_eq_true h)]
      refine pcut _ (weaken (find_any_exact doc entries.deref (by simpa using inside)) trivial) fun r found => ?_
      cases found with
      | malformed none => exact refuse (.untypedAny empty (by simpa using none))
      | @value i type =>
        have type : TypeMember doc entries.val i := by simpa using type
        obtain ⟨e, one, same, url, text⟩ := type
        have type : TypeMember doc entries.val i := ⟨e, one, same, url, text⟩
        have means {r} (h : AnyMeans schema entries.val url r) := SpecialMeans.any type text h
        have few := light _ (List.mem_of_getElem? text)
        simp only [JsonParse.own] at few
        simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, node_read text]
        refine pcut (fun b => b = url.bytes) (finish rfl) fun b hb => ?_
        subst hb
        refine pcut _ (weaken (slash_exact url.bytes (by omega)) trivial) fun o split => ?_
        cases o with
        | none => exact refuse (means (.unnamed fun ⟨_, ⟨i, at', _⟩, _⟩ => split.2 rfl ⟨i, at'⟩))
        | some j =>
          have at' := split.1 j rfl
          refine pcut _ (weaken (split_at_spec url.bytes j) (by
            obtain ⟨p, q, n, e, _, _, _, h⟩ := at'; have := congrArg List.length e; simp at this; omega))
            fun ⟨_, last⟩ ⟨_, rest⟩ => ?_
          have rest : last.val = url.bytes.val.drop j.val := rest
          refine pcut (fun b => b = last) (by returned) fun b hb => ?_
          subst hb
          refine pcut _ (weaken (JsonText.string_from_utf8_spec _) trivial) fun parsed good => ?_
          cases parsed with
          | Err _ =>
            refine refuse (means (.unnamed fun ⟨name, ⟨i, at'', bytes⟩, valid⟩ => good ?_))
            rw [rest, at'.unique at'', ← bytes]
            exact valid
          | Ok name =>
            have named : TypeName url name := ⟨_, at', good.1.trans rest⟩
            have text : Utf8Valid name.bytes.val := good.1 ▸ good.2
            refine pcut (fun s => s = name) (finish rfl) fun s hs => ?_
            subst s
            refine pcut _ (weaken (message_id_spec schema name) trivial) fun r2 type => ?_
            cases r2 with
            | Err e => exact refuse (means (.unknown named text type))
            | Ok target =>
              have store (fits : name = EmptyName → entries.val.length = 1) := @any_store schema doc
                (.Object entries) rows entries work t.row_idx url fun bytes same => means (.named named text type fits same)
              simp only [bind_ok]
              refine pcut (fun s => s = name) (finish rfl) fun s hs => ?_
              subst hs
              refine pcut (fun b => b = decide (s = EmptyName)) (by returned) fun b hb => ?_
              subst hb
              by_cases empty : s = EmptyName
              · rw [ite_eq_left (decide_eq_true empty)]
                by_cases single : entries.val.length = 1
                · rw [ite_eq_right (by
                    have : entries.len = (⟨1, by decide⟩ : Std.Usize) := UScalar.val_inj (by simpa using single)
                    rw [this]; decide)]
                  exact store fun _ => single
                · rw [ite_eq_left (bne_iff_ne.mpr fun same => single (by
                    have := congrArg UScalar.val same; simpa using this))]
                  exact refuse (means (.extra named text type empty single))
              · rw [ite_eq_right fun h => empty (of_decide_eq_true h)]
                exact store fun same => (empty same).elim
    | _ => exact refuse (.notAny (by intro _ e; cases e))
  | Value =>
    have plain := flat rfl
    have write {name} (arm : ValueArm v name) (finite : ∀ raw, v = .Number raw → ¬ JsonOverflow.Overflows raw.val) :
        ⦃⌜True⌝⦄ (do
          let arm ← request.json.value_arm_name v
          let w ← alloc.vec.Vec.push (alloc.vec.Vec.new request.Value) (request.Value.Word (⟨1, by decide⟩ : Std.U64))
          let (r, index_mut_back) ← alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice request.Row) rows t.row_idx
          let r1 ← request.json.push_synthetic_text_field r arm w true
          Aeneas.Bounded.Result.ok ((.Ok () : Answer Unit wire.DecodeError), index_mut_back r1, work))
        ⦃⇓? o => ⌜∃ r, SpecialMeans schema doc .Value v r ∧ Added t.row_idx.val rows work r o⌝⦄ := by
      rw [(value_arm_iff v name).mpr arm, bind_ok]
      refine pcut _ (vec_one _) fun w hw => ?_
      add_one push_synthetic_text_sound with hw as back out added
      exact finish ⟨_, .value plain arm finite, .more added .none, rfl⟩
    cases v with
    | Number raw =>
      refine pcut _ (weaken (JsonOverflow.overflows_exact raw) (by simp [JsonParse.own] at own; omega)) fun b hb => ?_
      cases b with
      | true => exact refuse (.infinite (hb.mp rfl))
      | false => exact write (.number raw) fun _ e => by cases e; exact fun h => nomatch hb.mpr h
    | Array items => exact (plain ⟨_, _, .list items⟩).elim
    | Object entries => exact (plain ⟨_, _, .struct entries⟩).elim
    | _ => exact write (by constructor) (by intro _ e; cases e)

/-- A list or a struct in a dynamic value gets a row of its own, which the value points at. -/
theorem held_sound (schema : descriptor.schema.Schema) (doc : json.Document) (method : descriptor.Method)
    (rows : alloc.vec.Vec request.Row) (work : alloc.vec.Vec request.json.Task) (t : request.json.Task)
    (msg : descriptor.schema.Message) (v : json.Value) (message : schema.messages.val[t.message_idx.val]? = some msg)
    (node : doc.nodes.val[t.node_idx.val]? = some v) (kind : request.json.classify_wkt msg.name = .ok .Value)
    {inner some} (holds : Holds v inner some) :
    ⦃⌜True⌝⦄ request.json.decode_task schema method doc rows work t
    ⦃⇓? o => ⌜o.1 = .Ok () ∧ o.2.2 = work ∧ ∃ name child, ValueArm v name ∧
      WritesSynthetic ⟨alloc.vec.Vec.new _, false⟩ inner [.Word one] some child ∧
      AddsOne t.row_idx.val ⟨name, [.Message rows.len], true⟩ (rows.val ++ [child]) o.2.1.val⌝⦄ := by
  have store {α : Type} (members : alloc.vec.Vec α) {name inner : Str} (arm : ValueArm v name) :
      ⦃⌜True⌝⦄ (do
        let arm ← request.json.value_arm_name v
        let w ← alloc.vec.Vec.push (alloc.vec.Vec.new request.Value) (request.Value.Message (alloc.vec.Vec.len rows))
        let b ← alloc.vec.Vec.is_empty members
        let r ← request.json.container_row inner (Bool.not b)
        let rows1 ← alloc.vec.Vec.push rows r
        let (r1, index_mut_back) ← alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice request.Row) rows1 t.row_idx
        let r2 ← request.json.push_synthetic_text_field r1 arm w true
        let rows2 := index_mut_back r2
        Aeneas.Bounded.Result.ok ((.Ok () : Answer Unit wire.DecodeError), rows2, work))
      ⦃⇓? o => ⌜o.1 = .Ok () ∧ o.2.2 = work ∧ ∃ name child, ValueArm v name ∧
        WritesSynthetic ⟨alloc.vec.Vec.new _, false⟩ inner [.Word one] (decide (members.val ≠ [])) child ∧
        AddsOne t.row_idx.val ⟨name, [.Message rows.len], true⟩ (rows.val ++ [child]) o.2.1.val⌝⦄ := by
    rw [(value_arm_iff v name).mpr arm, bind_ok]
    refine pcut _ (vec_one _) fun w hw => ?_
    refine pcut (fun b => b = decide (members.val = [])) (by returned; cases members.val <;> rfl) fun b hb => ?_
    have pop : Bool.not b = decide (members.val ≠ []) := by rw [hb]; cases members.val <;> simp
    simp only [pop, request.json.container_row, request.json.push_container_field, bind_assoc]
    refine pcut _ (vec_one _) fun mark hm => ?_
    refine pcut _ (push_synthetic_sound _ _ _ _) fun child fresh => ?_
    rw [hm] at fresh
    refine pcut _ (push_any rows child) fun grown more => ?_
    add_one push_synthetic_text_sound with hw as back out added
    rw [more] at added
    exact finish ⟨rfl, rfl, name, child, arm, fresh, added⟩
  unfold request.json.decode_task
  simp only [node_read message, bind_ok, node_read node, kind]
  cases holds with
  | list items => exact store items (.list items)
  | struct entries => exact store entries (.struct entries)

end AuthzProof.ProtoJson
