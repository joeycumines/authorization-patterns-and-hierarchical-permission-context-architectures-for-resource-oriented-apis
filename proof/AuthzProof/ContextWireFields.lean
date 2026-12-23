module
public import AuthzProof.ContextWireLists

/-! The fields of a protobuf message, as any protobuf reader takes them. The
    last occurrence of a singular scalar wins, the occurrences of a singular
    message merge, and a declared number carrying another wire type is an
    unknown field, as is everything inside a group. -/

@[expose] public section
open Aeneas.Bounded authz
open alloc.vec (Vec)
open core.slice.iter (Iter)
set_option linter.deprecated.syntax false

namespace AuthzProof.ContextWire
open Triple

abbrev Fields := List wire.Field
abbrev FieldLaw (α : Type) := Fields → Answer α → Prop
abbrev tag (n : Nat) (fits : n < UScalarTy.U32.size := by decide) : Std.U32 := ⟨n, fits⟩

/-! ## Top-level fields -/

/-- The fields outside every group, given how many groups are open. -/
def outside : Nat → Fields → Fields
  | _, [] => []
  | depth, f :: fs => match f.value with
    | .Start => outside (depth + 1) fs
    | .End => outside (depth - 1) fs
    | _ => if depth = 0 then f :: outside depth fs else outside depth fs

/-- The fields a message has, or the refusal of bytes that do not frame. -/
def FlatRead (bytes : Bytes) : Answer Fields → Prop
  | .Ok fs => ∃ raw, Framed bytes raw ∧ fs = outside 0 raw.val
  | .Err e => e = .MalformedWire ∧ ¬ ∃ raw, Framed bytes raw

theorem sole_flat (bytes : Bytes) : Sole (FlatRead bytes) := by
  intro a b h g
  cases a <;> cases b
  · obtain ⟨r, p, rfl⟩ := h; obtain ⟨s, q, rfl⟩ := g
    cases core.result.Result.Ok.inj (Frame.Meaning.unique p q); rfl
  · obtain ⟨r, p, _⟩ := h; exact (g.2 ⟨r, p⟩).elim
  · obtain ⟨r, p, _⟩ := g; exact (h.2 ⟨r, p⟩).elim
  · exact congrArg core.result.Result.Err (h.1.trans g.1.symm)

theorem outside_length (depth : Nat) (fs : Fields) : (outside depth fs).length ≤ fs.length := by
  induction fs generalizing depth with
  | nil => exact Nat.le_refl _
  | cons f fs ih =>
    have a := ih (depth + 1); have b := ih (depth - 1); have c := ih depth
    unfold outside
    split <;> (try split) <;> simp only [List.length_cons] <;> omega

theorem FlatRead.small {bytes : Bytes} {fs : Fields} (h : FlatRead bytes (.Ok fs)) : fs.length ≤ 4194304 := by
  obtain ⟨raw, framed, rfl⟩ := h
  exact Nat.le_trans (outside_length 0 _) (Nat.le_trans framed.success_bounds.1 framed.success_bounds.2)

theorem copy_bytes (b : Vec Std.U8) : alloc.vec.CloneVec.clone core.clone.CloneU8 b = .ok b :=
  alloc.vec.CloneVec.clone_eq_self_iff.mpr (by intros; rfl)

theorem copy_field (f : wire.Field) : wire.Field.Insts.CoreCloneClone.clone f = .ok f := by
  obtain ⟨n, v⟩ := f
  cases v with
  | Bytes b =>
    simp only [wire.Field.Insts.CoreCloneClone.clone, wire.Value.Insts.CoreCloneClone.clone, copy_bytes, lift, bind_ok]
    rfl
  | Varint | Fixed64 | Start | End | Fixed32 => rfl

private abbrev FlatState := Iter wire.Field × Vec wire.Field × Std.Usize

private theorem flatten_total (all : Vec wire.Field) :
    ∃ out, context.codec.message_fields_loop ⟨all.val⟩ (Vec.new _) ⟨0, by decide⟩ = .ok out ∧
      out.val = outside 0 all.val := by
  have fits := all.bound
  refine turns_total (body := fun s : Iter wire.Field × Vec wire.Field × Std.Usize =>
      context.codec.message_fields_loop.body s.1 s.2.1 s.2.2)
    (fun s => outside 0 all.val = s.2.1.val ++ outside s.2.2.val s.1.remaining ∧
      s.2.1.val.length + s.1.remaining.length ≤ all.val.length ∧
      s.2.2.val + s.1.remaining.length ≤ all.val.length)
    (fun s => s.1.remaining.length) (fun out => out.val = outside 0 all.val) ?_
    (⟨all.val⟩, Vec.new _, ⟨0, by decide⟩) ⟨rfl, by simp, by simp⟩ (by simp [LoopBound.steps])
  rintro ⟨⟨rest⟩, out, depth⟩ ⟨same, few, shallow⟩
  dsimp only at same few shallow
  cases rest with
  | nil => exact .inr ⟨out, rfl, by rw [same, outside, List.append_nil]⟩
  | cons f rest =>
  simp only [List.length_cons] at few shallow
  left
  obtain ⟨n, v⟩ := f
  by_cases start : v = .Start
  · subst start
    refine ⟨(⟨rest⟩, out, ⟨depth.val + 1, by omega⟩), ?_, ⟨by rw [same]; rfl, by dsimp only; omega, by dsimp only; omega⟩, by simp⟩
    change (do let d ← depth + (⟨1, by decide⟩ : Std.Usize)
               .ok (.cont (⟨rest⟩, out, d)) : Result (ControlFlow FlatState (Vec wire.Field))) = _
    rw [show depth + (⟨1, by decide⟩ : Std.Usize) = Result.ok ⟨depth.val + 1, by omega⟩ from UScalar.add_eq_ok_iff.mpr rfl]
    rfl
  by_cases stop : v = .End
  · subst stop
    by_cases open_ : depth > (⟨0, by decide⟩ : Std.Usize)
    · have pos : 1 ≤ depth.val := open_
      refine ⟨(⟨rest⟩, out, ⟨depth.val - 1, by omega⟩), ?_, ⟨by rw [same]; rfl, by dsimp only; omega, by dsimp only; omega⟩, by simp⟩
      change (if depth > (⟨0, by decide⟩ : Std.Usize) then do
          let d ← depth - (⟨1, by decide⟩ : Std.Usize)
          .ok (.cont (⟨rest⟩, out, d))
        else _ : Result (ControlFlow FlatState (Vec wire.Field))) = _
      rw [ite_eq_left open_, show depth - (⟨1, by decide⟩ : Std.Usize) = Result.ok ⟨depth.val - 1, by omega⟩ from
        UScalar.sub_eq_ok_iff.mpr (Nat.sub_add_cancel pos)]
      rfl
    · have zero : depth.val = 0 := by
        have : ¬ 0 < depth.val := open_
        omega
      refine ⟨(⟨rest⟩, out, depth), ?_, ⟨?_, by dsimp only; omega, by dsimp only; omega⟩, by simp⟩
      · change (if depth > (⟨0, by decide⟩ : Std.Usize) then _ else _) = _
        rw [ite_eq_right open_]
      · rw [same]
        change out.val ++ outside (depth.val - 1) rest = _
        rw [zero]
  -- A value field: kept at the top level, skipped inside a group.
  have step : outside depth.val (⟨n, v⟩ :: rest) = if depth.val = 0 then ⟨n, v⟩ :: outside depth.val rest else outside depth.val rest := by
    cases v <;> first | rfl | exact (start rfl).elim | exact (stop rfl).elim
  have run : context.codec.message_fields_loop.body ⟨⟨n, v⟩ :: rest⟩ out depth =
      if depth = (⟨0, by decide⟩ : Std.Usize) then do
        let f' ← wire.Field.Insts.CoreCloneClone.clone ⟨n, v⟩
        let out1 ← alloc.vec.Vec.push out f'
        .ok (.cont (⟨rest⟩, out1, depth))
      else .ok (.cont (⟨rest⟩, out, depth)) := by
    cases v <;> first | rfl | exact (start rfl).elim | exact (stop rfl).elim
  dsimp only
  rw [run]
  by_cases top : depth = (⟨0, by decide⟩ : Std.Usize)
  · rw [ite_eq_left top, copy_field, bind_ok, alloc.vec.Vec.push_of_lt out ⟨n, v⟩ (by omega), bind_ok]
    subst top
    refine ⟨(_, _, _), rfl, ⟨by rw [same, step]; simp, ?_, by dsimp only; omega⟩, by simp⟩
    simp only [List.length_append, List.length_cons, List.length_nil]; omega
  · have deep : depth.val ≠ 0 := fun h => top (UScalar.val_inj h)
    rw [ite_eq_right top]
    exact ⟨(_, _, _), rfl, ⟨by rw [same, step, ite_eq_right deep], by dsimp only; omega, by dsimp only; omega⟩, by simp⟩

/-- The program's vector of fields, read as a list. -/
def listed {α : Type} : Answer (Vec α) → Answer (List α)
  | .Ok v => .Ok v.val
  | .Err e => .Err e

theorem flat_total (input : Slice Std.U8) :
    Runs1 (context.codec.message_fields input) (fun r => FlatRead input.val (listed r)) := by
  unfold context.codec.message_fields
  obtain ⟨r, decode, meaning⟩ := Frame.total input .Message
  cases r with
  | Err e =>
    exact ⟨.Err .MalformedWire, by rw [decode]; rfl, rfl, (framing_refusal input).mp ⟨e, decode⟩⟩
  | Ok raw =>
    obtain ⟨out, run, same⟩ := flatten_total raw
    refine ⟨.Ok out, ?_, raw, meaning, same⟩
    rw [decode, bind_ok]
    change (do let out ← context.codec.message_fields_loop ⟨raw.val⟩ (Vec.new _) ⟨0, by decide⟩
               .ok (.Ok out) : Result (Answer (Vec wire.Field))) = _
    rw [run]; rfl

/-- Reading a message: its framing, and then its fields. -/
def Message {α : Type} (law : FieldLaw α) (bytes : Bytes) : Answer α → Prop := Then (FlatRead bytes) law

theorem Sole.message {α : Type} {law : FieldLaw α} (single : ∀ fs, Sole (law fs)) (bytes : Bytes) :
    Sole (Message law bytes) := (sole_flat bytes).stage single

/-! ## Repeated and singular values -/

/-- What a field contributes to a declared field of the bytes wire type. -/
def payload (number : Std.U32) (f : wire.Field) : Option (Vec Std.U8) :=
  if f.number = number then match f.value with | .Bytes b => some b | _ => none else none

theorem payload_some {number : Std.U32} {f : wire.Field} {b} (h : payload number f = some b) : f = ⟨number, .Bytes b⟩ := by
  obtain ⟨n, v⟩ := f
  unfold payload at h
  split at h
  · rename_i hit; dsimp only at hit; subst hit
    cases v <;> cases h; rfl
  · cases h

def payloads (number : Std.U32) (fs : Fields) : List (Vec Std.U8) := fs.filterMap (payload number)

def word (number : Std.U32) (f : wire.Field) : Option Std.U64 :=
  if f.number = number then match f.value with | .Varint v => some v | _ => none else none

theorem word_some {number : Std.U32} {f : wire.Field} {w} (h : word number f = some w) : f = ⟨number, .Varint w⟩ := by
  obtain ⟨n, v⟩ := f
  unfold word at h
  split at h
  · rename_i hit; dsimp only at hit; subst hit
    cases v <;> cases h; rfl
  · cases h

/-- A singular number is its last occurrence. -/
def lastWord (number : Std.U32) (fs : Fields) : Option Std.U64 := (fs.filterMap (word number)).getLast?

/-- A singular string is its last occurrence, though every one must be UTF-8. -/
def TextOf (number : Std.U32) (fs : Fields) : Answer (Option Str) → Prop
  | .Ok found => (∀ p ∈ payloads number fs, Utf8Valid p.val) ∧ found.map (·.bytes) = (payloads number fs).getLast?
  | .Err e => e = .InvalidUtf8 ∧ ∃ p ∈ payloads number fs, ¬ Utf8Valid p.val

theorem sole_text (number fs) : Sole (TextOf number fs) := by
  intro a b h g
  cases a <;> cases b
  · have same := h.2.trans g.2.symm
    rename_i x y
    cases x <;> cases y
    · rfl
    · cases same
    · cases same
    · rename_i s t
      cases s; cases t
      cases same; rfl
  · obtain ⟨_, p, m, bad⟩ := g; exact (bad (h.1 p m)).elim
  · obtain ⟨_, p, m, bad⟩ := h; exact (bad (g.1 p m)).elim
  · exact congrArg core.result.Result.Err (h.1.trans g.1.symm)

theorem payloads_length (number : Std.U32) (fs : Fields) : (payloads number fs).length ≤ fs.length :=
  List.length_filterMap_le _ _

theorem bytes_total (fields : Slice wire.Field) (number : Std.U32) :
    ∃ out, context.codec.decode_bytes fields number = .ok out ∧ out.val = payloads number fields.val := by
  have fits := fields.bound
  refine turns_total (body := fun s : Iter wire.Field × ByteVectors =>
      context.codec.decode_bytes_loop.body number s.1 s.2)
    (fun s => payloads number fields.val = s.2.val ++ payloads number s.1.remaining ∧
      s.2.val.length + s.1.remaining.length ≤ fields.val.length)
    (fun s => s.1.remaining.length) (fun out => out.val = payloads number fields.val) ?_
    (⟨fields.val⟩, Vec.new _) ⟨rfl, by simp⟩ (by simp [LoopBound.steps])
  rintro ⟨⟨rest⟩, out⟩ ⟨same, few⟩
  dsimp only at same few
  cases rest with
  | nil => exact .inr ⟨out, rfl, by rw [same]; simp [payloads]⟩
  | cons f rest =>
  simp only [List.length_cons] at few
  left
  cases hit : payload number f with
  | none =>
    refine ⟨(⟨rest⟩, out), ?_, ⟨by rw [same, payloads, List.filterMap_cons_none hit]; rfl, by dsimp only; omega⟩, by simp⟩
    obtain ⟨n, v⟩ := f
    by_cases same : n = number <;> cases v <;> simp_all [payload, context.codec.decode_bytes_loop.body]
  | some b =>
    cases payload_some hit
    refine ⟨(⟨rest⟩, ⟨out.val ++ [b], by simp; omega⟩), ?_, ⟨?_, ?_⟩, by simp⟩
    · simp [context.codec.decode_bytes_loop.body, copy_bytes, alloc.vec.Vec.push_of_lt out b (by omega)]
    · rw [same, payloads, List.filterMap_cons_some hit]
      simp [payloads]
    · simp only [List.length_append, List.length_cons, List.length_nil]; omega

theorem varint_total (fields : Slice wire.Field) (number : Std.U32) :
    context.codec.decode_varint fields number = .ok (lastWord number fields.val) := by
  suffices h : Runs1 (context.codec.decode_varint fields number) (· = lastWord number fields.val) by
    obtain ⟨_, run, rfl⟩ := h; exact run
  refine turns_total (body := fun s : Iter wire.Field × Option Std.U64 =>
      context.codec.decode_varint_loop.body number s.1 s.2)
    (fun s => lastWord number fields.val = (lastWord number s.1.remaining).or s.2)
    (fun s => s.1.remaining.length) _ ?_
    (⟨fields.val⟩, none) (by simp) (by simp [LoopBound.steps])
  rintro ⟨⟨rest⟩, found⟩ same
  dsimp only at same
  cases rest with
  | nil => exact .inr ⟨found, rfl, by rw [same]; simp [lastWord]⟩
  | cons f rest =>
  left
  cases hit : word number f with
  | none =>
    refine ⟨(⟨rest⟩, found), ?_, by rw [same, lastWord, List.filterMap_cons_none hit]; rfl, by simp⟩
    obtain ⟨n, v⟩ := f
    by_cases same : n = number <;> cases v <;> simp_all [word, context.codec.decode_varint_loop.body]
  | some w =>
    cases word_some hit
    refine ⟨(⟨rest⟩, some w), by simp [context.codec.decode_varint_loop.body], ?_, by simp⟩
    rw [same, lastWord, List.filterMap_cons_some hit, List.getLast?_cons]
    change _ = Option.or (List.getLast? _) _
    cases List.getLast? (List.filterMap (word number) rest) <;> rfl

theorem string_total (fields : Slice wire.Field) (number : Std.U32) :
    Runs1 (context.codec.decode_string fields number) (TextOf number fields.val) := by
  refine turns_total (body := fun s : Iter wire.Field × Option Str =>
      context.codec.decode_string_loop.body number s.1 s.2)
    (fun s => ∃ pre, fields.val = pre ++ s.1.remaining ∧ TextOf number pre (.Ok s.2))
    (fun s => s.1.remaining.length) _ ?_
    (⟨fields.val⟩, none) ⟨[], rfl, by simp [TextOf, payloads]⟩ (by simp [LoopBound.steps])
  rintro ⟨⟨rest⟩, found⟩ ⟨pre, split, valid, last⟩
  dsimp only at split last
  cases rest with
  | nil => exact .inr ⟨.Ok found, rfl, by rw [split, List.append_nil]; exact ⟨valid, last⟩⟩
  | cons f rest =>
  have grown : payloads number (pre ++ [f]) = payloads number pre ++ (payload number f).toList := by
    simp only [payloads, List.filterMap_append]
    cases h : payload number f <;> simp [h]
  cases hit : payload number f with
  | none =>
    rw [hit, Option.toList_none, List.append_nil] at grown
    refine .inl ⟨(⟨rest⟩, found), ?_, ⟨pre ++ [f], by simp [split], by rw [TextOf, grown]; exact ⟨valid, last⟩⟩, by simp⟩
    obtain ⟨n, v⟩ := f
    by_cases same : n = number <;> cases v <;> simp_all [payload, context.codec.decode_string_loop.body]
  | some b =>
    rw [hit] at grown
    have member : b ∈ payloads number fields.val := by
      rw [split]; exact List.mem_filterMap.mpr ⟨f, by simp, hit⟩
    cases payload_some hit
    rcases StringBytes.parse_total b with ⟨good, ok⟩ | ⟨bad, _, err⟩
    · refine .inl ⟨(⟨rest⟩, some ⟨b⟩), ?_, ⟨pre ++ [⟨number, .Bytes b⟩], by simp [split], ?_⟩, by simp⟩
      · simp [context.codec.decode_string_loop.body, StringBytes.copy, Vec.deref, ok]
      · rw [TextOf, grown]
        refine ⟨fun p m => ?_, by simp⟩
        rcases List.mem_append.mp m with m | m
        · exact valid p m
        · simp only [Option.toList_some, List.mem_singleton] at m; exact m ▸ good
    · refine .inr ⟨.Err .InvalidUtf8, ?_, rfl, b, member, bad⟩
      simp [context.codec.decode_string_loop.body, StringBytes.copy, Vec.deref, err]

/-! ## Singular messages -/

abbrev PartsRead := ListReads fun v : Vec Std.U8 => FlatRead v.val

theorem sole_parts (raw) : Sole (PartsRead raw) := fun _ _ =>
  ListReads.unique fun v => sole_flat v.val _ _

/-- A required embedded message: every occurrence's fields, one after another. -/
def Embedded (missing : context.ContextError) (number : Std.U32) (fs : Fields) : Answer Fields → Prop
  | .Ok inner => payloads number fs ≠ [] ∧ ∃ parts, PartsRead (payloads number fs) (.Ok parts) ∧ inner = parts.flatten
  | .Err e => (payloads number fs = [] ∧ e = missing) ∨ PartsRead (payloads number fs) (.Err e)

theorem sole_embedded (missing number fs) : Sole (Embedded missing number fs) := by
  intro a b h g
  have none (e) (h : payloads number fs = []) : ¬ PartsRead (payloads number fs) (.Err e) := by
    rw [h]; intro bad; cases bad
  cases a <;> cases b
  · obtain ⟨_, p, r, rfl⟩ := h; obtain ⟨_, q, s, rfl⟩ := g
    cases sole_parts _ _ _ r s; rfl
  · obtain ⟨some_, p, r, _⟩ := h
    rcases g with ⟨no, _⟩ | s
    · exact (some_ no).elim
    · cases sole_parts _ _ _ r s
  · obtain ⟨some_, p, r, _⟩ := g
    rcases h with ⟨no, _⟩ | s
    · exact (some_ no).elim
    · cases sole_parts _ _ _ r s
  · rcases h with ⟨no, rfl⟩ | h <;> rcases g with ⟨no', rfl⟩ | g
    · rfl
    · exact (none _ no g).elim
    · exact (none _ no' h).elim
    · exact congrArg core.result.Result.Err (core.result.Result.Err.inj (sole_parts _ _ _ h g))

theorem append_total (out : Vec wire.Field) (fields : Slice wire.Field)
    (room : out.val.length + fields.val.length < UScalarTy.Usize.size) :
    context.codec.append_fields out fields = .ok ⟨out.val ++ fields.val, by simp; omega⟩ := by
  suffices h : ∃ r, context.codec.append_fields out fields = .ok r ∧ r.val = out.val ++ fields.val by
    obtain ⟨r, run, same⟩ := h
    rw [run]; exact congrArg Result.ok (Slice.val_inj same)
  refine turns_total (body := fun s : Iter wire.Field × Vec wire.Field =>
      context.codec.append_fields_loop.body s.1 s.2)
    (fun s => out.val ++ fields.val = s.2.val ++ s.1.remaining)
    (fun s => s.1.remaining.length) (fun r => r.val = out.val ++ fields.val) ?_
    (⟨fields.val⟩, out) rfl (by simp [LoopBound.steps])
  rintro ⟨⟨rest⟩, acc⟩ same
  dsimp only at same
  cases rest with
  | nil => exact .inr ⟨acc, rfl, by rw [same, List.append_nil]⟩
  | cons f rest =>
    have count := congrArg List.length same
    simp only [List.length_append, List.length_cons] at count
    refine .inl ⟨(⟨rest⟩, ⟨acc.val ++ [f], by simp; omega⟩), ?_, by rw [same]; simp, by simp⟩
    change (do let f' ← wire.Field.Insts.CoreCloneClone.clone f
               let acc' ← alloc.vec.Vec.push acc f'
               .ok (.cont (⟨rest⟩, acc')) :
      Result (ControlFlow (Iter wire.Field × Vec wire.Field) (Vec wire.Field))) = _
    rw [copy_field, bind_ok, alloc.vec.Vec.push_of_lt acc f (by omega)]; rfl

private theorem merge_total (raw : ByteVectors) (few : raw.val.length ≤ 4194304) :
    ∃ r, context.codec.decode_message_loop raw (Vec.new _) ⟨0, by decide⟩ = .ok r ∧ match r with
      | .Ok none => False
      | .Ok (some m) => ∃ parts, PartsRead raw.val (.Ok parts) ∧ m.val = parts.flatten
      | .Err e => PartsRead raw.val (.Err e) := by
  have wide : 4194304 * 4194305 < UScalarTy.Usize.size := by decide
  refine turns_total (body := fun s : Vec wire.Field × Std.Usize =>
      context.codec.decode_message_loop.body raw s.1 s.2)
    (fun s => ∃ pre rest parts, raw.val = pre ++ rest ∧ s.2.val = pre.length ∧
      PartsRead pre (.Ok parts) ∧ s.1.val = parts.flatten ∧ s.1.val.length ≤ pre.length * 4194304)
    (fun s => raw.val.length - s.2.val) _ ?_
    (Vec.new _, ⟨0, by decide⟩) ⟨[], raw.val, [], rfl, rfl, .empty, rfl, by simp⟩
    (by change raw.val.length - 0 < UScalarTy.Usize.size - 0; omega)
  rintro ⟨acc, i⟩ ⟨pre, rest, parts, split, at_, reads, same, size⟩
  dsimp only at at_ same size
  have len : raw.len.val = raw.val.length := raw.len_val
  cases rest with
  | nil =>
    rw [List.append_nil] at split
    have past : ¬ i < alloc.vec.Vec.len raw := by change ¬ i.val < raw.len.val; rw [len, split]; omega
    refine .inr ⟨.Ok (some acc), ?_, parts, by rw [split]; exact reads, same⟩
    simp only [context.codec.decode_message_loop.body, past, ↓reduceIte]
  | cons v rest =>
    have here : raw.val[i.val]? = some v := by rw [split, at_]; simp
    have long : raw.val.length = pre.length + (rest.length + 1) := by rw [split]; simp
    have more : i < alloc.vec.Vec.len raw := by change i.val < raw.len.val; omega
    obtain ⟨r, run, flat⟩ := flat_total v
    simp only [context.codec.decode_message_loop.body, more, ↓reduceIte, SchemaRules.index_known here, bind_ok, Vec.deref_eq, run]
    cases r with
    | Err e => exact .inr ⟨.Err e, rfl, by rw [split]; exact reads.fails flat⟩
    | Ok inner =>
      have small := FlatRead.small flat
      have room : acc.val.length + inner.val.length < UScalarTy.Usize.size := by
        have : pre.length * 4194304 ≤ 4194304 * 4194304 := Nat.mul_le_mul_right _ (by omega)
        omega
      have next : i + (⟨1, by decide⟩ : Std.Usize) = Result.ok ⟨i.val + 1, by omega⟩ := UScalar.add_eq_ok_iff.mpr rfl
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, append_total acc inner room, next]
      refine .inl ⟨(_, _), rfl, ⟨pre ++ [v], rest, parts ++ [inner.val], by simp [split], by simp [at_], reads.snoc flat, by simp [same], ?_⟩, ?_⟩
      · simp only [List.length_append, List.length_cons, List.length_nil, Nat.zero_add]
        omega
      · dsimp only; omega

/-- What the reader of a singular message says, whatever its caller makes of
    a missing one. -/
theorem embedded_total (fields : Slice wire.Field) (number : Std.U32) (small : fields.val.length ≤ 4194304) :
    ∃ r, context.codec.decode_message fields number = .ok r ∧ ∀ missing, Embedded missing number fields.val
      (match r with | .Ok (some inner) => .Ok inner.val | .Ok none => .Err missing | .Err e => .Err e) := by
  obtain ⟨raw, run, same⟩ := bytes_total fields number
  have few := payloads_length number fields.val
  unfold context.codec.decode_message
  rw [run, bind_ok]
  by_cases empty : raw.val = []
  · refine ⟨.Ok none, ?_, fun _ => .inl ⟨by rw [← same, empty], rfl⟩⟩
    simp [Vec.is_empty, empty]
  · obtain ⟨r, loop, law⟩ := merge_total raw (by rw [same]; omega)
    refine ⟨r, by simpa [Vec.is_empty, empty] using loop, fun missing => ?_⟩
    rw [same] at law empty
    rcases r with (_ | m) | e
    · exact law.elim
    · exact ⟨empty, law⟩
    · exact .inr law

end AuthzProof.ContextWire
