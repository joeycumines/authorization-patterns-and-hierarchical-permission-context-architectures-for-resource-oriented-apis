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

/-- A proof is live until both of its independent deadlines are reached
individually; their minimum is the wire expiry. -/
theorem earlier_live {a b deadline : freshness.Timestamp}
    (chosen : freshness.Timestamp.earlier a b = .ok deadline) (now : freshness.Timestamp) :
    EarlierInstant now deadline ↔ EarlierInstant now a ∧ EarlierInstant now b := by
  obtain ⟨t, got, law⟩ := earlier_total a b
  cases Result.ok.inj (chosen.symm.trans got)
  rcases law with ⟨before, rfl⟩ | ⟨notBefore, rfl⟩
  · unfold EarlierInstant at before ⊢
    omega
  · unfold EarlierInstant at notBefore ⊢
    omega

theorem later_clock_cannot_revive {expiry old now : freshness.Timestamp}
    (expired : freshness.Timestamp.is_expired_at expiry old = .ok true)
    (progress : ¬ EarlierInstant now old) :
    freshness.Timestamp.is_expired_at expiry now = .ok true := by
  obtain ⟨flag₁, run₁, rule₁⟩ := is_expired_at_iff expiry old
  have past : ¬ EarlierInstant old expiry := rule₁.mp (Result.ok.inj (run₁.symm.trans expired))
  obtain ⟨flag₂, run₂, rule₂⟩ := is_expired_at_iff expiry now
  have stillPast : ¬ EarlierInstant now expiry := by
    unfold EarlierInstant at past progress ⊢
    omega
  rw [run₂, rule₂.mpr stillPast]

#print axioms less_than_iff
#print axioms earlier_total
#print axioms is_expired_at_iff
#print axioms earlier_live
#print axioms later_clock_cannot_revive
end AuthzProof.Freshness
