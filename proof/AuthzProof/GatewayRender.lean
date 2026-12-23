module
public import AuthzProof.GatewayMerge
public import AuthzProof.ContextJsonSpelled
public import AuthzProof.ContextJsonWriter

/-! The document as JSON text (RFC 8259), without spaces. -/
@[expose] public section
open Aeneas.Bounded authz Std.Do request.gateway
set_option linter.deprecated.syntax false
set_option autoImplicit false
namespace AuthzProof.Transcoding
open SchemaRules Grants Triple
open ContextJson (commas behind comma quoted quoted_adds push_adds)
open ContextProto (Adds extend_adds)

abbrev Text := List Std.U8

mutual
/-- The one text of a document. -/
def write : Tree → Text
  | .null => [⟨110, by decide⟩, ⟨117, by decide⟩, ⟨108, by decide⟩, ⟨108, by decide⟩]
  | .flag true => [⟨116, by decide⟩, ⟨114, by decide⟩, ⟨117, by decide⟩, ⟨101, by decide⟩]
  | .flag false => [⟨102, by decide⟩, ⟨97, by decide⟩, ⟨108, by decide⟩, ⟨115, by decide⟩, ⟨101, by decide⟩]
  | .number raw => raw.val
  | .text t => quoted t.bytes.val
  | .list ts => ⟨91, by decide⟩ :: (commas (writeItems ts) ++ [⟨93, by decide⟩])
  | .record ms => ⟨123, by decide⟩ :: (commas (writeMembers ms) ++ [⟨125, by decide⟩])
def writeItems : List Tree → List Text
  | [] => []
  | t :: ts => write t :: writeItems ts
def writeMembers : List (Str × Tree) → List Text
  | [] => []
  | m :: ms => writeMember m :: writeMembers ms
def writeMember : Str × Tree → Text
  | (k, t) => quoted k.bytes.val ++ (⟨58, by decide⟩ :: write t)
end

theorem writeItems_map (ts : List Tree) : writeItems ts = ts.map write := by
  induction ts with
  | nil => rw [writeItems]; rfl
  | cons t ts ih => rw [writeItems, ih]; rfl
theorem writeMembers_map (ms : List Named_) : writeMembers ms = ms.map writeMember := by
  induction ms with
  | nil => rw [writeMembers]; rfl
  | cons t ts ih => rw [writeMembers, ih]; rfl

/-! ## One walk over the document -/

abbrev Todo := alloc.vec.Vec (Std.Usize × Std.Usize)
abbrev Bytes_ := alloc.vec.Vec Std.U8
abbrev Walking := Todo × Bytes_ × Std.Usize
abbrev Written_ := core.result.Result Bytes_ GatewayError

/-- From this state the walk returns `r`. -/
def Leads (v : alloc.vec.Vec json.Value) (st : Walking) (r : Written_) : Prop :=
  ∀ fuel, 2 * v.val.length + 1 - st.2.2.val ≤ fuel → iterate (fun s : Walking => render_loop.body v s.1 s.2.1 s.2.2) fuel st = .ok r

/-- From this state the walk adds `rest` and ends, or refuses because the
    whole text is too large. -/
def Adding (v : alloc.vec.Vec json.Value) (st : Walking) (rest : Text) : Prop :=
  (∃ out : Bytes_, Leads v st (.Ok out) ∧ out.val = st.2.1.val ++ rest ∧ out.val.length ≤ 4194304) ∨
  (∃ e, Leads v st (.Err e)) ∧ 4194304 < (st.2.1.val ++ rest).length

/-- What a walk can hold. -/
structure Room (v : alloc.vec.Vec json.Value) (st : Walking) : Prop where
  few : 2 * v.val.length + 2 < UScalarTy.Usize.size
  live : st.2.2.val < 2 * v.val.length
  stack : st.1.val.length ≤ st.2.2.val + 1

private theorem twice {v : alloc.vec.Vec json.Value} (few : 2 * v.val.length + 2 < UScalarTy.Usize.size) :
    ∃ n : Std.Usize, alloc.vec.Vec.len v * (⟨2, by decide⟩ : Std.Usize) = Result.ok n ∧ n.val = 2 * v.val.length :=
  ⟨⟨2 * v.val.length, by omega⟩, UScalar.mul_eq_ok_iff.mpr (by rw [alloc.vec.Vec.len_val]; change 2 * v.val.length = v.val.length * 2; omega), rfl⟩

private theorem over {v st rest} (room : Room v st) (big : 4194304 < st.2.1.val.length) : Adding v st rest := by
  obtain ⟨n, r, e⟩ := twice room.few
  have live := room.live
  refine .inr ⟨⟨.TooLarge, fun fuel budget => ?_⟩, by rw [List.length_append]; omega⟩
  match fuel, budget with
  | 0, h => omega
  | k + 1, _ =>
    exact iterate_done (by
      simp only [render_loop.body, r, bind_ok, json.max_bytes]
      rw [ite_eq_left (show st.2.2 < n by change st.2.2.val < n.val; omega), ite_eq_left (show alloc.vec.Vec.len st.2.1 > (⟨4194304, by decide⟩ : Std.Usize) by change 4194304 < (alloc.vec.Vec.len st.2.1).val; rw [alloc.vec.Vec.len_val]; exact big)])

private theorem visit {v : alloc.vec.Vec json.Value} {stack : Todo} {out : Bytes_} {steps : Std.Usize} {id i : Std.Usize} {node : json.Value} {a rest : Text} {next : List (Std.Usize × Std.Usize)}
    {whole : Todo} (shape : whole.val = stack.val ++ [(id, i)])
    (room : Room v (whole, out, steps)) (at_ : v.val[id.val]? = some node) (short : a.length < 2 ^ 62) (small : next.length ≤ 2)
    (work : ∀ s : Todo, s.val = stack.val → ∀ o : Bytes_, o.val = out.val ++ a → ∀ n : Todo, n.val = stack.val ++ next → render_node node id i out s = .ok (o, n))
    (go : ∀ (o : Bytes_) (n : Todo) (j : Std.Usize), o.val = out.val ++ a → n.val = stack.val ++ next → j.val = steps.val + 1 → Adding v (n, o, j) rest) :
    Adding v (whole, out, steps) (a ++ rest) := by
  by_cases big : 4194304 < out.val.length
  · exact over room big
  have few := room.few
  have live : steps.val < 2 * v.val.length := room.live
  have held : whole.val.length ≤ steps.val + 1 := room.stack
  have wide : 2 ^ 63 + 4194304 < UScalarTy.Usize.size := by decide
  rw [shape, List.length_append, List.length_singleton] at held
  obtain ⟨n, r, e⟩ := twice few
  let o : Bytes_ := ⟨out.val ++ a, by rw [List.length_append]; omega⟩
  let s : Todo := ⟨stack.val ++ next, by rw [List.length_append]; omega⟩
  let j : Std.Usize := ⟨steps.val + 1, by omega⟩
  obtain ⟨low, pop, back⟩ : ∃ low : Todo, alloc.vec.Vec.pop whole = .ok (some (id, i), low) ∧ low.val = stack.val := by
    refine ⟨⟨stack.val, stack.bound⟩, ?_, rfl⟩
    rw [alloc.vec.Vec.pop_eq]
    refine congrArg Result.ok (Prod.ext (by change whole.val.getLast? = _; rw [shape]; simp) (Slice.val_inj ?_))
    change whole.val.dropLast = stack.val
    rw [shape, List.dropLast_concat]
  have step : render_loop.body v whole out steps = .ok (.cont (s, o, j)) := by
    simp only [render_loop.body, r, bind_ok, json.max_bytes]
    rw [ite_eq_left (show steps < n by change steps.val < n.val; omega), ite_eq_right (show ¬ alloc.vec.Vec.len out > (⟨4194304, by decide⟩ : Std.Usize) by change ¬ 4194304 < (alloc.vec.Vec.len out).val; rw [alloc.vec.Vec.len_val]; exact big), pop]
    simp only [bind_ok]
    rw [alloc.vec.Vec.index_usize_eq, show Slice.index_usize (alloc.vec.Vec.deref v) id = .ok node from Slice.index_usize_eq_ok_iff.mpr (List.getElem?_eq_some_iff.mp at_), bind_ok, work low back o rfl s rfl, bind_ok, advance_known steps j rfl, bind_ok]
  have lead {r} (h : Leads v (s, o, j) r) : Leads v (whole, out, steps) r := fun fuel budget => by
    match fuel, budget with
    | 0, h => change 2 * v.val.length + 1 - steps.val ≤ 0 at h; omega
    | k + 1, budget =>
      change 2 * v.val.length + 1 - steps.val ≤ k + 1 at budget
      rw [iterate_step (x' := (s, o, j)) step]
      exact h k (by change 2 * v.val.length + 1 - (steps.val + 1) ≤ k; omega)
  rcases go o s j rfl rfl rfl with ⟨r, l, e, m⟩ | ⟨⟨e, l⟩, m⟩
  · exact .inl ⟨r, lead l, e.trans (List.append_assoc ..), m⟩
  · exact .inr ⟨⟨e, lead l⟩, by change 4194304 < (out.val ++ (a ++ rest)).length; rw [← List.append_assoc]; exact m⟩

/-! ## A value -/

/-- Appending bytes that fit. -/
private theorem put {f : Bytes_ → Result Bytes_} {a : Text} (h : Adds f a) {out o : Bytes_} (e : o.val = out.val ++ a) : f out = .ok o := (h out o).mpr e

private theorem copied {s : Slice Std.U8} {out o : Bytes_} {n : Todo} (e : o.val = out.val ++ s.val) :
    (alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s >>= fun p => Result.ok (p, n)) = .ok (o, n) := by rw [put (extend_adds s) e, bind_ok]

private theorem seen (stack : Todo) : ∀ s : Todo, s.val = stack.val → s = stack := fun _ e => Slice.val_inj e

theorem quoted_length (t : Text) : (quoted t).length ≤ 6 * t.length + 2 := by
  have one : ∀ b : Std.U8, (ContextJson.escaped b).length ≤ 6 := fun b => by
    rw [ContextJson.escaped, List.length_map]; unfold ContextJson.quotedByte; (repeat' split) <;> simp
  have : (t.flatMap ContextJson.escaped).length ≤ 6 * t.length := by
    induction t with
    | nil => simp
    | cons b t ih => have := one b; simp only [List.flatMap_cons, List.length_append, List.length_cons]; omega
  simp only [quoted, List.length_cons, List.length_append, List.length_nil]; omega

/-- What stands before a member or an item, and what closes the last. -/
private def lead (first : Bool) (open_ : Std.U8) : Text := if first then [open_] else [comma]
private def rest_ (first : Bool) (open_ close : Std.U8) (label : Str → Text) : List Named_ → Text
  | [] => (if first then [open_] else []) ++ [close]
  | (k, t) :: ms => (lead first open_ ++ label k) ++ (write t ++ rest_ false open_ close label ms)

private theorem later (open_ close : Std.U8) (label : Str → Text) : ∀ ms : List Named_, rest_ false open_ close label ms = behind (ms.map fun m => label m.1 ++ write m.2) ++ [close]
  | [] => rfl
  | (k, t) :: ms => by
    rw [rest_, later open_ close label ms]; simp [lead, behind]

private theorem whole_text (open_ close : Std.U8) (label : Str → Text) (ms : List Named_) :
    rest_ true open_ close label ms = open_ :: (commas (ms.map fun m => label m.1 ++ write m.2) ++ [close]) := by
  cases ms with
  | nil => rfl
  | cons m ms => obtain ⟨k, t⟩ := m; rw [rest_, later]; simp [lead, commas]

/-- How one node with parts is written, a part at each visit. -/
private structure Turns (v : alloc.vec.Vec json.Value) (id : Std.Usize) (parts : List (Str × Std.Usize)) (open_ close : Std.U8) (label : Str → Text) (b : Nat) : Prop where
  node : ∃ node, v.val[id.val]? = some node ∧
    (∀ (i : Std.Usize), i.val = parts.length → ∀ (s : Todo) (out o : Bytes_) (n : Todo), o.val = out.val ++ ((if i.val = 0 then [open_] else []) ++ [close]) → n.val = s.val → render_node node id i out s = .ok (o, n)) ∧
    (∀ (i : Std.Usize) k x, parts[i.val]? = some (k, x) → ∀ (s : Todo) (out o : Bytes_) (n : Todo) (j : Std.Usize), j.val = i.val + 1 → o.val = out.val ++ (lead (decide (i.val = 0)) open_ ++ label k) →
      n.val = s.val ++ [(id, j), (x, ⟨0, by decide⟩)] → render_node node id i out s = .ok (o, n))
  few : parts.length < UScalarTy.Usize.size
  label : ∀ k : Str, k.bytes.val.length ≤ b → (label k).length ≤ 6 * b + 3

mutual
private theorem tree_walk {v : alloc.vec.Vec json.Value} {b : Nat} (tame : b ≤ 2 ^ 58) : ∀ {i t own}, Holds v.val i t own → Small b t → ∀ (id : Std.Usize) (stack whole : Todo) (out : Bytes_) (steps : Std.Usize) (rest : Text), id.val = i →
    whole.val = stack.val ++ [(id, ⟨0, by decide⟩)] → 2 * v.val.length + 2 < UScalarTy.Usize.size → steps.val + (2 * own.length - 1) < 2 * v.val.length → stack.val.length ≤ steps.val →
    (∀ (o : Bytes_) (n : Todo) (j : Std.Usize), o.val = out.val ++ write t → n.val = stack.val → j.val = steps.val + (2 * own.length - 1) → Adding v (n, o, j) rest) →
    Adding v (whole, out, steps) (write t ++ rest)
  | _, _, _, .null at_, _, id, stack, whole, out, steps, rest, e, shape, few, live, high, go => by
    subst e
    refine visit (next := []) shape ⟨few, by simp at live; change steps.val < _; omega, by rw [shape]; simp; omega⟩ at_ (by decide) (by simp) (fun s hs o ho n hn => ?_) fun o n j ho hn hj => go o n j ho (by simpa using hn) hj
    obtain rfl := seen s n (hn.trans (by rw [hs]; simp))
    simp only [render_node, lift, bind_ok]
    exact copied ho
  | _, _, _, .flag (b := true) at_, _, id, stack, whole, out, steps, rest, e, shape, few, live, high, go => by
    subst e
    refine visit (next := []) shape ⟨few, by simp at live; change steps.val < _; omega, by rw [shape]; simp; omega⟩ at_ (by decide) (by simp) (fun s hs o ho n hn => ?_) fun o n j ho hn hj => go o n j ho (by simpa using hn) hj
    obtain rfl := seen s n (hn.trans (by rw [hs]; simp))
    simp only [render_node, ite_true, lift, bind_ok]
    exact copied ho
  | _, _, _, .flag (b := false) at_, _, id, stack, whole, out, steps, rest, e, shape, few, live, high, go => by
    subst e
    refine visit (next := []) shape ⟨few, by simp at live; change steps.val < _; omega, by rw [shape]; simp; omega⟩ at_ (by decide) (by simp) (fun s hs o ho n hn => ?_) fun o n j ho hn hj => go o n j ho (by simpa using hn) hj
    obtain rfl := seen s n (hn.trans (by rw [hs]; simp))
    simp only [render_node, Bool.false_eq_true, ite_false, lift, bind_ok]
    exact copied ho
  | _, _, _, .number (raw := raw) at_, small, id, stack, whole, out, steps, rest, e, shape, few, live, high, go => by
    subst e
    have size : raw.val.length ≤ b := by cases small with | number h => exact h
    refine visit (next := []) shape ⟨few, by simp at live; change steps.val < _; omega, by rw [shape]; simp; omega⟩ at_ (by rw [write]; omega) (by simp) (fun s hs o ho n hn => ?_) fun o n j ho hn hj => go o n j ho (by simpa using hn) hj
    obtain rfl := seen s n (hn.trans (by rw [hs]; simp))
    rw [write] at ho
    simp only [render_node, bind_ok, put (extend_adds (alloc.vec.Vec.deref raw)) ho]
  | _, _, _, .text (t := t) at_, small, id, stack, whole, out, steps, rest, e, shape, few, live, high, go => by
    subst e
    have size : t.bytes.val.length ≤ b := by cases small with | text h => exact h
    refine visit (next := []) shape ⟨few, by simp at live; change steps.val < _; omega, by rw [shape]; simp; omega⟩ at_ (by rw [write]; have := quoted_length t.bytes.val; omega) (by simp) (fun s hs o ho n hn => ?_) fun o n j ho hn hj => go o n j ho (by simpa using hn) hj
    obtain rfl := seen s n (hn.trans (by rw [hs]; simp))
    rw [write] at ho
    simp only [render_node, alloc.string.String.as_bytes, bind_ok, put (quoted_adds t.bytes) ho]
  | _, _, _, .list (v := items) (ts := ts) (own := own) at_ kids, small, id, stack, whole, out, steps, rest, e, shape, few, live, high, go => by
    subst e
    have turns : Turns v id (items.val.map fun x => (noName, x)) ⟨91, by decide⟩ ⟨93, by decide⟩ (fun _ => []) b := by
      refine ⟨⟨_, at_, fun i last s out o n ho hn => ?_, fun i k x here s out o n j next ho hn => ?_⟩, by rw [List.length_map]; exact items.bound, fun _ _ => by simp⟩
      · rw [List.length_map] at last
        obtain rfl := seen s n hn
        by_cases z : i.val = 0
        · have zero : i = (⟨0, by decide⟩ : Std.Usize) := UScalar.val_inj z
          rw [ite_eq_left z] at ho
          let m : Bytes_ := ⟨out.val ++ [⟨91, by decide⟩], by have := o.bound; rw [ho] at this; simp at this ⊢; omega⟩
          simp only [render_node]
          rw [ite_eq_left zero, put (push_adds ⟨91, by decide⟩) (o := m) rfl, bind_ok, ite_eq_left (show i = alloc.vec.Vec.len items from UScalar.val_inj (by rw [alloc.vec.Vec.len_val]; exact last)),
            put (push_adds ⟨93, by decide⟩) (o := o) (by rw [ho]; change _ = (out.val ++ [_]) ++ _; simp), bind_ok]
        · have zero : i ≠ (⟨0, by decide⟩ : Std.Usize) := fun h => z (congrArg UScalar.val h)
          rw [ite_eq_right z] at ho
          simp only [render_node]
          rw [ite_eq_right zero, bind_ok, ite_eq_left (show i = alloc.vec.Vec.len items from UScalar.val_inj (by rw [alloc.vec.Vec.len_val]; exact last)),
            put (push_adds ⟨93, by decide⟩) (o := o) ho, bind_ok]
      · rw [List.getElem?_map] at here
        obtain ⟨y, here, e⟩ := Option.map_eq_some_iff.mp here
        cases e
        obtain ⟨lt, _⟩ := List.getElem?_eq_some_iff.mp here
        have more : ¬ i = alloc.vec.Vec.len items := fun h => by have := congrArg UScalar.val h; rw [alloc.vec.Vec.len_val] at this; omega
        have grown : s.val.length + 2 < UScalarTy.Usize.size := by have := n.bound; rw [hn] at this; simpa using this
        let s₁ : Todo := ⟨s.val ++ [(id, j)], by simp; omega⟩
        have p₁ : alloc.vec.Vec.push s (id, j) = .ok s₁ := alloc.vec.Vec.push_of_lt _ _ (by omega)
        have p₂ : alloc.vec.Vec.push s₁ (x, ⟨0, by decide⟩) = .ok n := by
          rw [alloc.vec.Vec.push_of_lt _ _ (by change (s.val ++ [_]).length + 1 < _; simp; omega)]
          exact congrArg Result.ok (Slice.val_inj (by rw [hn]; change (s.val ++ [_]) ++ [_] = _; simp))
        have get : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize) items i = .ok x := by
          rw [alloc.vec.Vec.index_usize_eq]; exact Slice.index_usize_eq_ok_iff.mpr (List.getElem?_eq_some_iff.mp here)
        rw [List.append_nil] at ho
        by_cases z : i.val = 0
        · have zero : i = (⟨0, by decide⟩ : Std.Usize) := UScalar.val_inj z
          rw [decide_eq_true z] at ho
          simp only [render_node]
          rw [ite_eq_left zero, put (push_adds ⟨91, by decide⟩) (o := o) ho, bind_ok, ite_eq_right more, ite_eq_right (show ¬ i > (⟨0, by decide⟩ : Std.Usize) by change ¬ 0 < i.val; omega), bind_ok,
            advance_known i j next, bind_ok, p₁, bind_ok, get, bind_ok, p₂, bind_ok]
        · have zero : i ≠ (⟨0, by decide⟩ : Std.Usize) := fun h => z (congrArg UScalar.val h)
          rw [decide_eq_false z] at ho
          simp only [render_node]
          rw [ite_eq_right zero, bind_ok, ite_eq_right more, ite_eq_left (show i > (⟨0, by decide⟩ : Std.Usize) by change 0 < i.val; omega), put (push_adds ⟨44, by decide⟩) (o := o) ho, bind_ok,
            advance_known i j next, bind_ok, p₁, bind_ok, get, bind_ok, p₂, bind_ok]
    have same : write (.list ts) = rest_ true ⟨91, by decide⟩ ⟨93, by decide⟩ (fun _ => []) (ts.map fun t => (noName, t)) := by
      rw [write, whole_text, writeItems_map, List.map_map]; rfl
    rw [same]
    refine kids_walk tame kids (fun m i => by obtain ⟨t, inside, rfl⟩ := List.mem_map.mp i; exact ⟨Nat.zero_le _, small.items t inside⟩) turns [] rfl ⟨0, by decide⟩ rfl stack whole out steps rest shape few
      (by simp only [List.length_cons] at live; omega) high fun o n j ho hn hj => go o n j (by rw [same]; exact ho) hn (by simp only [List.length_cons]; omega)
  | _, _, _, .record (v := fields) (ms := ms) (own := own) at_ kids, small, id, stack, whole, out, steps, rest, e, shape, few, live, high, go => by
    subst e
    have turns : Turns v id fields.val ⟨123, by decide⟩ ⟨125, by decide⟩ (fun k => quoted k.bytes.val ++ [⟨58, by decide⟩]) b := by
      refine ⟨⟨_, at_, fun i last s out o n ho hn => ?_, fun i k x here s out o n j next ho hn => ?_⟩, fields.bound, fun k h => by have := quoted_length k.bytes.val; simp only [List.length_append, List.length_singleton]; omega⟩
      · obtain rfl := seen s n hn
        by_cases z : i.val = 0
        · have zero : i = (⟨0, by decide⟩ : Std.Usize) := UScalar.val_inj z
          rw [ite_eq_left z] at ho
          let m : Bytes_ := ⟨out.val ++ [⟨123, by decide⟩], by have := o.bound; rw [ho] at this; simp at this ⊢; omega⟩
          simp only [render_node]
          rw [ite_eq_left zero, put (push_adds ⟨123, by decide⟩) (o := m) rfl, bind_ok, ite_eq_left (show i = alloc.vec.Vec.len fields from UScalar.val_inj (by rw [alloc.vec.Vec.len_val]; exact last)),
            put (push_adds ⟨125, by decide⟩) (o := o) (by rw [ho]; change _ = (out.val ++ [_]) ++ _; simp), bind_ok]
        · have zero : i ≠ (⟨0, by decide⟩ : Std.Usize) := fun h => z (congrArg UScalar.val h)
          rw [ite_eq_right z] at ho
          simp only [render_node]
          rw [ite_eq_right zero, bind_ok, ite_eq_left (show i = alloc.vec.Vec.len fields from UScalar.val_inj (by rw [alloc.vec.Vec.len_val]; exact last)),
            put (push_adds ⟨125, by decide⟩) (o := o) ho, bind_ok]
      · obtain ⟨lt, _⟩ := List.getElem?_eq_some_iff.mp here
        have more : ¬ i = alloc.vec.Vec.len fields := fun h => by have := congrArg UScalar.val h; rw [alloc.vec.Vec.len_val] at this; omega
        have grown : s.val.length + 2 < UScalarTy.Usize.size := by have := n.bound; rw [hn] at this; simpa using this
        let s₁ : Todo := ⟨s.val ++ [(id, j)], by simp; omega⟩
        have p₁ : alloc.vec.Vec.push s (id, j) = .ok s₁ := alloc.vec.Vec.push_of_lt _ _ (by omega)
        have p₂ : alloc.vec.Vec.push s₁ (x, ⟨0, by decide⟩) = .ok n := by
          rw [alloc.vec.Vec.push_of_lt _ _ (by change (s.val ++ [_]).length + 1 < _; simp; omega)]
          exact congrArg Result.ok (Slice.val_inj (by rw [hn]; change (s.val ++ [_]) ++ [_] = _; simp))
        have get : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Str × Std.Usize)) fields i = .ok (k, x) := by
          rw [alloc.vec.Vec.index_usize_eq]; exact Slice.index_usize_eq_ok_iff.mpr (List.getElem?_eq_some_iff.mp here)
        have total_ := o.bound
        rw [ho] at total_
        simp only [List.length_append, List.length_singleton] at total_
        let o₁ : Bytes_ := ⟨out.val ++ lead (decide (i.val = 0)) ⟨123, by decide⟩, by rw [List.length_append]; omega⟩
        let o₂ : Bytes_ := ⟨o₁.val ++ quoted k.bytes.val, by change ((out.val ++ _) ++ _).length < _; simp only [List.length_append]; omega⟩
        have w₂ : json.push_json_string o₁ k.bytes = .ok o₂ := put (quoted_adds k.bytes) rfl
        have w₃ : alloc.vec.Vec.push o₂ ⟨58, by decide⟩ = .ok o := put (push_adds ⟨58, by decide⟩) (by rw [ho]; change _ = ((out.val ++ _) ++ _) ++ _; simp)
        by_cases z : i.val = 0
        · have zero : i = (⟨0, by decide⟩ : Std.Usize) := UScalar.val_inj z
          have w₁ : alloc.vec.Vec.push out ⟨123, by decide⟩ = .ok o₁ := put (push_adds ⟨123, by decide⟩) (by change out.val ++ lead _ _ = _; rw [decide_eq_true z]; rfl)
          simp only [render_node]
          rw [ite_eq_left zero, w₁, bind_ok, ite_eq_right more, ite_eq_right (show ¬ i > (⟨0, by decide⟩ : Std.Usize) by change ¬ 0 < i.val; omega), bind_ok, get]
          simp only [bind_ok, alloc.string.String.as_bytes, w₂, w₃, advance_known i j next, p₁, p₂]
        · have zero : i ≠ (⟨0, by decide⟩ : Std.Usize) := fun h => z (congrArg UScalar.val h)
          have w₁ : alloc.vec.Vec.push out ⟨44, by decide⟩ = .ok o₁ := put (push_adds ⟨44, by decide⟩) (by change out.val ++ lead _ _ = _; rw [decide_eq_false z]; rfl)
          simp only [render_node]
          rw [ite_eq_right zero, bind_ok, ite_eq_right more, ite_eq_left (show i > (⟨0, by decide⟩ : Std.Usize) by change 0 < i.val; omega), w₁, bind_ok, get]
          simp only [bind_ok, alloc.string.String.as_bytes, w₂, w₃, advance_known i j next, p₁, p₂]
    have same : write (.record ms) = rest_ true ⟨123, by decide⟩ ⟨125, by decide⟩ (fun k => quoted k.bytes.val ++ [⟨58, by decide⟩]) ms := by
      rw [write, whole_text, writeMembers_map]
      refine congrArg (fun l => _ :: (commas l ++ _)) (List.map_congr_left fun m _ => ?_)
      obtain ⟨k, t⟩ := m
      rw [writeMember]; simp
    rw [same]
    refine kids_walk tame kids small.members turns [] rfl ⟨0, by decide⟩ rfl stack whole out steps rest shape few
      (by simp only [List.length_cons] at live; omega) high fun o n j ho hn hj => go o n j (by rw [same]; exact ho) hn (by simp only [List.length_cons]; omega)
private theorem kids_walk {v : alloc.vec.Vec json.Value} {b : Nat} (tame : b ≤ 2 ^ 58) : ∀ {xs ms own}, Kids v.val xs ms own → (∀ m ∈ ms, m.1.bytes.val.length ≤ b ∧ Small b m.2) →
    ∀ {id parts open_ close label}, Turns v id parts open_ close label b → ∀ pre, parts = pre ++ xs → ∀ (i : Std.Usize), i.val = pre.length →
    ∀ (stack whole : Todo) (out : Bytes_) (steps : Std.Usize) (rest : Text),
    whole.val = stack.val ++ [(id, i)] → 2 * v.val.length + 2 < UScalarTy.Usize.size → steps.val + (2 * own.length + 1) < 2 * v.val.length → stack.val.length ≤ steps.val →
    (∀ (o : Bytes_) (n : Todo) (j : Std.Usize), o.val = out.val ++ rest_ (decide (i.val = 0)) open_ close label ms → n.val = stack.val → j.val = steps.val + (2 * own.length + 1) → Adding v (n, o, j) rest) →
    Adding v (whole, out, steps) (rest_ (decide (i.val = 0)) open_ close label ms ++ rest)
  | _, _, _, .nil, _, id, parts, open_, close, label, turns, pre, e, i, place, stack, whole, out, steps, rest, shape, few, live, high, go => by
    obtain ⟨node, at_, stop, _⟩ := turns.node
    refine visit (next := []) shape ⟨few, by simp at live; change steps.val < _; omega, by rw [shape]; simp; omega⟩ at_ (by rw [rest_]; split <;> simp) (by simp) (fun s hs o ho n hn => ?_) fun o n j ho hn hj => go o n j ho (by simpa using hn) (by simpa using hj)
    exact stop i (by rw [e, place]; simp) s out o n (by rw [ho, rest_]; simp) (hn.trans (by rw [hs]; simp))
  | _, _, _, .cons (k := k) (x := x) (t := t) (a := a) (xs := xs) (ms := ms) (b := c) one kids, small, id, parts, open_, close, label, turns, pre, e, i, place, stack, whole, out, steps, rest, shape, few, live, high, go => by
    obtain ⟨node, at_, _, turn⟩ := turns.node
    obtain ⟨name, sub⟩ := small (k, t) (by simp)
    have len := turns.label k name
    have used : 0 < a.length := List.length_pos_iff.mpr fun h => by have := one.root; rw [h] at this; cases this
    have held : pre.length < parts.length := by rw [e]; simp
    have many := v.bound
    rw [List.length_append] at live
    simp only [List.length_append] at go
    let i' : Std.Usize := ⟨i.val + 1, by
      have := turns.few
      omega⟩
    have here : parts[i.val]? = some (k, x) := by rw [e, place]; simp
    rw [rest_, List.append_assoc]
    refine visit (next := [(id, i'), (x, ⟨0, by decide⟩)]) shape ⟨few, by change steps.val < _; omega, by rw [shape]; simp; omega⟩ at_ (by rw [List.length_append]; unfold lead; split <;> simp <;> omega) (by simp)
      (fun s hs o ho n hn => turn i k x here s out o n i' rfl ho (by rw [hs]; exact hn)) fun o n j ho hn hj => ?_
    let low : Todo := ⟨stack.val ++ [(id, i')], by have := n.bound; rw [hn] at this; simp at this ⊢; omega⟩
    rw [List.append_assoc]
    refine tree_walk tame one sub x low n o j _ rfl (by rw [hn]; change _ = (stack.val ++ [_]) ++ _; simp) few (by omega) (by change (stack.val ++ [_]).length ≤ _; simp; omega) fun o' n' j' ho' hn' hj' => ?_
    have step := kids_walk tame kids (fun m h => small m (by simp [h])) turns (pre ++ [(k, x)]) (by rw [e]; simp) i' (by change i.val + 1 = _; simp [place]) stack n' o' j' rest hn' few (by omega) (by omega)
    rw [show decide (i'.val = 0) = false from decide_eq_false (by change i.val + 1 ≠ 0; omega)] at step
    exact step fun o'' n'' j'' ho'' hn'' hj'' => go o'' n'' j'' (by rw [ho'', ho', ho, rest_]; simp) hn'' (by omega)
end

/-- A document is written as its one text when the text is not too large, and
    is refused when it is. -/
theorem render_accepts (doc : Doc) {t : Tree} {b : Nat} (tame : b ≤ 2 ^ 58) (small : Small b t) (whole : Whole doc.nodes.val doc.root.val t)
    (few : 2 * doc.nodes.val.length + 2 < UScalarTy.Usize.size) : Accepts (render doc) (fun out => out.val = write t ∧ out.val.length ≤ 4194304) := by
  obtain ⟨own, holds, d⟩ := whole
  have used : 0 < own.length := List.length_pos_iff.mpr fun h => by have := holds.root; rw [h] at this; cases this
  have inside : own.length ≤ doc.nodes.val.length := by
    simpa using d.length_le_of_subset (l₂ := List.range doc.nodes.val.length) fun j m => List.mem_range.mpr (holds.inside j m)
  let first : Todo := ⟨[(doc.root, ⟨0, by decide⟩)], by change 1 < _; decide⟩
  have pushed : alloc.vec.Vec.push (alloc.vec.Vec.new (Std.Usize × Std.Usize)) (doc.root, (⟨0, by decide⟩ : Std.Usize)) = .ok first := alloc.vec.Vec.push_of_lt _ _ (by change 0 + 1 < _; decide)
  have walked : Adding doc.nodes (first, alloc.vec.Vec.new _, ⟨0, by decide⟩) (write t ++ []) := by
    refine tree_walk tame holds small doc.root (alloc.vec.Vec.new _) first (alloc.vec.Vec.new _) ⟨0, by decide⟩ [] rfl rfl few (by change 0 + _ < _; omega) (Nat.le_refl 0) fun o n j ho hn hj => ?_
    have hj : j.val = 0 + (2 * own.length - 1) := hj
    have room : Room doc.nodes (n, o, j) := ⟨few, by change j.val < _; omega, by rw [show n.val = [] from hn]; exact Nat.zero_le _⟩
    by_cases big : 4194304 < o.val.length
    · exact over room big
    obtain ⟨m, r, e⟩ := twice few
    refine .inl ⟨o, fun fuel budget => ?_, (List.append_nil _).symm, by omega⟩
    match fuel, budget with
    | 0, h => change 2 * doc.nodes.val.length + 1 - j.val ≤ 0 at h; omega
    | k + 1, _ =>
      obtain rfl : n = alloc.vec.Vec.new _ := Slice.val_inj hn
      refine iterate_done ?_
      simp only [render_loop.body, r, bind_ok, json.max_bytes]
      rw [ite_eq_left (show j < m by change j.val < m.val; omega), ite_eq_right (show ¬ alloc.vec.Vec.len o > (⟨4194304, by decide⟩ : Std.Usize) by change ¬ 4194304 < (alloc.vec.Vec.len o).val; rw [alloc.vec.Vec.len_val]; exact big), alloc.vec.Vec.pop_empty]
      rfl
  rw [List.append_nil] at walked
  have run {r} (l : Leads doc.nodes (first, alloc.vec.Vec.new _, ⟨0, by decide⟩) r) : render doc = .ok r := by
    rw [render, pushed, bind_ok]
    exact l _ (by simp only [LoopBound.steps]; change 2 * doc.nodes.val.length + 1 - 0 ≤ _; omega)
  rcases walked with ⟨out, l, e, small⟩ | ⟨⟨e, l⟩, big⟩
  · refine ⟨_, run l, fun a => ⟨fun h => by cases h; exact ⟨e, small⟩, fun h => ?_⟩⟩
    rw [show a = out from Slice.val_inj (h.1.trans e.symm)]
  · refine ⟨_, run l, fun a => ⟨fun h => (by cases h), fun h => ?_⟩⟩
    have big : 4194304 < (write t).length := big
    rw [← h.1] at big; omega

#print axioms render_accepts
end AuthzProof.Transcoding
