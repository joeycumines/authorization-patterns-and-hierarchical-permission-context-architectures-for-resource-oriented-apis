module
public import Generated
public import AuthzProof.Laws

/-! Freshness and snapshot fencing (§3.8): timestamp comparison and expiry,
    monotonic revision tokens, replica/coherent/opaque fencing, and closed
    kernel reductions on the unedited Aeneas translation. -/
@[expose] public section
open Aeneas.Bounded authz
namespace AuthzProof.Freshness

def EarlierInstant (a b : freshness.Timestamp) : Prop :=
  a.seconds.val < b.seconds.val ∨
    (a.seconds.val = b.seconds.val ∧ a.nanos.val < b.nanos.val)

theorem less_than_iff (a b : freshness.Timestamp) :
    ∃ r, freshness.Timestamp.less_than a b = .ok r ∧ (r = true ↔ EarlierInstant a b) := by
  unfold freshness.Timestamp.less_than EarlierInstant
  by_cases hsec : a.seconds ≠ b.seconds
  · have hne : a.seconds.val ≠ b.seconds.val := fun h => hsec (IScalar.val_inj h)
    have hlt_iff : (a.seconds < b.seconds) ↔ a.seconds.val < b.seconds.val := Iff.rfl
    by_cases hlt : a.seconds < b.seconds
    · refine ⟨true, ?_, ?_⟩
      · simp [hsec, hlt]
      · simp [hlt_iff.mp hlt]
    · refine ⟨false, ?_, ?_⟩
      · simp [hsec, hlt]
      · have hge : ¬ (a.seconds.val < b.seconds.val) := fun h => hlt (hlt_iff.mpr h)
        simp [hge, hne]
  · have heq : a.seconds.val = b.seconds.val := congrArg IScalar.val (Classical.not_not.mp hsec)
    have hlt_iff : (a.nanos < b.nanos) ↔ a.nanos.val < b.nanos.val := Iff.rfl
    by_cases hlt : a.nanos < b.nanos
    · refine ⟨true, ?_, ?_⟩
      · simp [hsec, hlt]
      · simp [heq, hlt_iff.mp hlt]
    · refine ⟨false, ?_, ?_⟩
      · simp [hsec, hlt]
      · have hge : ¬ (a.nanos.val < b.nanos.val) := fun h => hlt (hlt_iff.mpr h)
        simp [heq, hge]

theorem earlier_total (a b : freshness.Timestamp) :
    ∃ t, freshness.Timestamp.earlier a b = .ok t ∧
      ((EarlierInstant a b ∧ t = a) ∨ (¬ EarlierInstant a b ∧ t = b)) := by
  obtain ⟨r, hlt, hiff⟩ := less_than_iff a b
  unfold freshness.Timestamp.earlier
  cases r with
  | true =>
    exact ⟨a, by simp [hlt], .inl ⟨hiff.mp rfl, rfl⟩⟩
  | false =>
    exact ⟨b, by simp [hlt], .inr ⟨fun h => Bool.false_ne_true (hiff.mpr h), rfl⟩⟩

theorem earlier_comm_val (a b : freshness.Timestamp) :
    ∃ t, freshness.Timestamp.earlier a b = .ok t ∧ (t = a ∨ t = b) := by
  obtain ⟨t, ht, h⟩ := earlier_total a b
  exact ⟨t, ht, h.imp And.right And.right⟩

theorem is_expired_at_iff (expires now : freshness.Timestamp) :
    ∃ b, freshness.Timestamp.is_expired_at expires now = .ok b ∧
      (b = true ↔ ¬ EarlierInstant now expires) := by
  obtain ⟨r, hlt, hiff⟩ := less_than_iff expires now
  unfold freshness.Timestamp.is_expired_at
  cases r with
  | true =>
    have hexp : EarlierInstant expires now := hiff.mp rfl
    have hnot : ¬ EarlierInstant now expires := by
      unfold EarlierInstant at hexp ⊢
      omega
    refine ⟨true, ?_, ?_⟩
    · simp [hlt]
    · simp [hnot]
  | false =>
    have hnotexp : ¬ EarlierInstant expires now := fun h => Bool.false_ne_true (hiff.mpr h)
    unfold freshness.Timestamp.Insts.CoreCmpPartialEqTimestamp.eq
    by_cases hsec : expires.seconds = now.seconds
    · by_cases hnan : expires.nanos = now.nanos
      · have hnot : ¬ EarlierInstant now expires := by
          unfold EarlierInstant
          have h1 := congrArg IScalar.val hsec
          have h2 := congrArg UScalar.val hnan
          omega
        refine ⟨true, ?_, ?_⟩
        · simp [hlt, hsec, hnan]
        · simp [hnot]
      · have heq : expires.seconds.val = now.seconds.val := congrArg IScalar.val hsec
        have hne : expires.nanos.val ≠ now.nanos.val := fun h => hnan (UScalar.val_inj h)
        have hnow : EarlierInstant now expires := by
          unfold EarlierInstant at hnotexp ⊢
          omega
        refine ⟨false, ?_, ?_⟩
        · simp [hlt, hsec, hnan]
        · simp [hnow]
    · have hne : expires.seconds.val ≠ now.seconds.val := fun h => hsec (IScalar.val_inj h)
      have hnow : EarlierInstant now expires := by
        unfold EarlierInstant at hnotexp ⊢
        omega
      refine ⟨false, ?_, ?_⟩
      · simp [hlt, hsec]
      · simp [hnow]

theorem current_empty_token_rejected (floor : Option name.Text) :
    freshness.Source.fence (.Current ⟨[], by decide⟩) floor = .ok (.Err .InvalidSource) := by
  unfold freshness.Source.fence
  rfl

theorem current_nonempty_ignores_floor (tok : name.Text) (hne : tok.val ≠ [])
    (floor : Option name.Text) :
    ∃ res, freshness.Source.fence (.Current tok) floor = .ok (.Ok res) ∧ res = tok := by
  unfold freshness.Source.fence
  have hemp : name.Text.is_empty tok = .ok false := by
    unfold name.Text.is_empty
    cases tok with
    | mk l p =>
      simp only [alloc.vec.Vec.is_empty] at hne ⊢
      simp at hne
      simp [hne]
  have hclone : name.Text.Insts.CoreCloneClone.clone tok = .ok tok := by
    cases tok with
    | mk l p =>
      have h : ∀ xs : List Std.U8, alloc.vec.cloneElements core.clone.CloneU8 xs = .ok xs := by
        intro xs; induction xs with
        | nil => rfl
        | cons x xs ih =>
          rw [alloc.vec.cloneElements]
          show (do let y ← Result.ok x; let ys ← alloc.vec.cloneElements core.clone.CloneU8 xs; Result.ok (y :: ys)) = .ok (x :: xs)
          rw [ih]; rfl
      unfold name.Text.Insts.CoreCloneClone.clone alloc.vec.CloneVec.clone
      dsimp only
      split
      · rename_i ys hys; rw [h l] at hys; cases hys; rfl
      · rename_i e he; rw [h l] at he; cases he
      · rename_i he; rw [h l] at he; cases he
  exact ⟨tok, by simp [hemp, hclone], rfl⟩

section
private def txt (bytes : List Nat) (fits : bytes.length < UScalarTy.Usize.size := by decide)
    (byteRange : ∀ x ∈ bytes, x < 256 := by decide) : name.Text :=
  (Str.ofBytes bytes fits byteRange).bytes

private def t10 : freshness.Timestamp := ⟨⟨10, by decide⟩, ⟨0, by decide⟩⟩
private def t20 : freshness.Timestamp := ⟨⟨20, by decide⟩, ⟨5, by decide⟩⟩
private def authA : name.Text := txt [97]
private def rev1 : freshness.Revision := ⟨authA, ⟨1, by decide⟩, ⟨5, by decide⟩⟩
private def rev2 : freshness.Revision := ⟨authA, ⟨1, by decide⟩, ⟨8, by decide⟩⟩
private def tok1 : name.Text := txt [118, 49, 58, 97, 58, 49, 58, 53] -- v1:a:1:5
private def tok2 : name.Text := txt [118, 49, 58, 97, 58, 49, 58, 56] -- v1:a:1:8
private def badTok : name.Text := txt [98, 97, 100] -- bad

private theorem earlier_reduce :
    freshness.Timestamp.earlier t10 t20 = .ok t10 := rfl

private theorem expired_equal_reduce :
    freshness.Timestamp.is_expired_at t10 t10 = .ok true := rfl

private theorem live_before_expiry_reduce :
    freshness.Timestamp.is_expired_at t20 t10 = .ok false := rfl

private theorem token_encode_reduce :
    freshness.Revision.token rev1 = .ok (some tok1) := rfl

private theorem token_parse_reduce :
    freshness.Revision.parse_token tok1 = .ok (some rev1) := rfl

private theorem token_parse_malformed_reduce :
    freshness.Revision.parse_token badTok = .ok none := rfl

private theorem replica_fence_ok_reduce :
    freshness.Source.fence (.Replica rev2 ⟨1, by decide⟩ false true) (some tok1) = .ok (.Ok tok2) := rfl

private theorem replica_fence_lagging_reduce :
    freshness.Source.fence (.Replica rev1 ⟨1, by decide⟩ false true) (some tok2) = .ok (.Err .Unavailable) := rfl

private theorem replica_fence_malformed_reduce :
    freshness.Source.fence (.Replica rev2 ⟨1, by decide⟩ false true) (some badTok) = .ok (.Err .InvalidFloor) := rfl

#reduce freshness.Revision.token rev1
#reduce freshness.Source.fence (.Replica rev1 ⟨1, by decide⟩ false true) (some tok2)

#print axioms less_than_iff
#print axioms earlier_total
#print axioms is_expired_at_iff
#print axioms current_empty_token_rejected
#print axioms current_nonempty_ignores_floor
#print axioms replica_fence_ok_reduce
#print axioms replica_fence_lagging_reduce
end

end AuthzProof.Freshness
