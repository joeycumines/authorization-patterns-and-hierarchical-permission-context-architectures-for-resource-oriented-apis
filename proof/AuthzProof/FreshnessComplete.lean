module
public import AuthzProof.FreshnessLaws
public import AuthzProof.Time

/-! Exact public timestamp outcomes, including the expiry boundary. -/
@[expose] public section
open Aeneas.Bounded authz
namespace AuthzProof.FreshnessComplete
theorem timestamp_new_total (s : Std.I64) (n : Std.U32) :
    ∃ o, freshness.Timestamp.new s n = .ok o := by
  obtain ⟨o, h⟩ := Time.new_total s n
  exact ⟨o, h⟩

theorem timestamp_new_exact (s : Std.I64) (n : Std.U32) (o : Option freshness.Timestamp) :
    freshness.Timestamp.new s n = .ok o ↔
      (o = none ∧ ¬ Time.Valid ⟨s, n⟩) ∨
      (∃ t, o = some t ∧ t = ⟨s, n⟩ ∧ Time.Valid t) := by
  by_cases h : Time.Valid ⟨s, n⟩
  · rw [Time.new_of_valid s n h]
    constructor
    · intro e; cases e; exact .inr ⟨_, rfl, rfl, h⟩
    · rintro (⟨rfl, hn⟩ | ⟨t, rfl, ht, valid⟩)
      · exact (hn h).elim
      · rw [ht]
  · rw [Time.new_none_iff s n |>.mpr h]
    constructor
    · intro e; cases e; exact .inl ⟨rfl, h⟩
    · rintro (⟨rfl, _⟩ | ⟨t, rfl, ht, valid⟩)
      · rfl
      · rw [ht] at valid
        rw [ht]
        exact (h valid).elim

theorem timestamp_seconds (t : freshness.Timestamp) :
    freshness.Timestamp.impl.seconds t = .ok t.seconds := Time.seconds t

theorem timestamp_nanos (t : freshness.Timestamp) :
    freshness.Timestamp.impl.nanos t = .ok t.nanos := Time.nanos t

theorem timestamp_seconds_exact (t : freshness.Timestamp) (s : Std.I64) :
    freshness.Timestamp.impl.seconds t = .ok s ↔ s = t.seconds := by
  rw [Time.seconds]
  constructor
  · intro h; exact (Result.ok.inj h).symm
  · intro h; subst h; rfl

theorem timestamp_nanos_exact (t : freshness.Timestamp) (n : Std.U32) :
    freshness.Timestamp.impl.nanos t = .ok n ↔ n = t.nanos := by
  rw [Time.nanos]
  constructor
  · intro h; exact (Result.ok.inj h).symm
  · intro h; subst h; rfl

theorem timestamp_millis_total (t : freshness.Timestamp) (h : Time.Valid t) :
    ∃ ms, freshness.Timestamp.as_millis t = .ok ms :=
  let ⟨ms, eq, _⟩ := Time.millis t h
  ⟨ms, eq⟩

theorem timestamp_millis_exact (t : freshness.Timestamp) (h : Time.Valid t)
    (ms : Std.I64) :
    freshness.Timestamp.as_millis t = .ok ms ↔
      ms.val = (t.seconds.val * 1000000000 + t.nanos.val) / 1000000 := by
  obtain ⟨actual, eq, value⟩ := Time.millis t h
  rw [eq, Result.ok.injEq]
  constructor
  · intro e; subst e; exact value
  · intro e; apply IScalar.val_inj; exact value.trans e.symm

theorem timestamp_earlier_total (a b : freshness.Timestamp) :
    ∃ t, freshness.Timestamp.earlier a b = .ok t ∧
      ((Freshness.EarlierInstant a b ∧ t = a) ∨ (¬ Freshness.EarlierInstant a b ∧ t = b)) :=
  Freshness.earlier_total a b

theorem timestamp_earlier_exact (a b t : freshness.Timestamp) :
    freshness.Timestamp.earlier a b = .ok t ↔
      (Freshness.EarlierInstant a b ∧ t = a) ∨
        (¬ Freshness.EarlierInstant a b ∧ t = b) := by
  obtain ⟨r, hr, iff⟩ := Freshness.less_than_iff a b
  unfold freshness.Timestamp.earlier
  rw [hr]
  simp only [bind_ok]
  cases r with
  | false =>
    have hnot : ¬ Freshness.EarlierInstant a b := fun h => Bool.false_ne_true (iff.mpr h)
    simp only [Bool.false_eq_true, ite_false, Result.ok.injEq]
    constructor
    · intro e; subst e; exact .inr ⟨hnot, rfl⟩
    · rintro (⟨hh, _⟩ | ⟨_, rfl⟩)
      · exact (hnot hh).elim
      · rfl
  | true =>
    have h : Freshness.EarlierInstant a b := iff.mp rfl
    simp only [ite_true, Result.ok.injEq]
    constructor
    · intro e; subst e; exact .inl ⟨h, rfl⟩
    · rintro (⟨_, rfl⟩ | ⟨hh, _⟩)
      · rfl
      · exact (hh h).elim

theorem timestamp_is_expired_at_total (expires now : freshness.Timestamp) :
    ∃ b, freshness.Timestamp.is_expired_at expires now = .ok b := by
  obtain ⟨b, h, _⟩ := Freshness.is_expired_at_iff expires now
  exact ⟨b, h⟩

theorem timestamp_is_expired_at_exact (expires now : freshness.Timestamp) (b : Bool) :
    freshness.Timestamp.is_expired_at expires now = .ok b ↔
      (b = true ↔ ¬ Freshness.EarlierInstant now expires) := by
  obtain ⟨actual, eq, iff⟩ := Freshness.is_expired_at_iff expires now
  rw [eq, Result.ok.injEq]
  cases actual <;> cases b <;> simp_all

theorem timestamp_new_never_exhausted (s : Std.I64) (n : Std.U32) :
    freshness.Timestamp.new s n ≠ .exhausted :=
  Time.new_ne_exhausted s n

theorem timestamp_earlier_never_exhausted (a b : freshness.Timestamp) :
    freshness.Timestamp.earlier a b ≠ .exhausted := by
  obtain ⟨t, h, _⟩ := Freshness.earlier_total a b
  rw [h]; intro e; cases e

theorem timestamp_is_expired_at_never_exhausted (a b : freshness.Timestamp) :
    freshness.Timestamp.is_expired_at a b ≠ .exhausted := by
  obtain ⟨r, h, _⟩ := Freshness.is_expired_at_iff a b
  rw [h]; intro e; cases e

end AuthzProof.FreshnessComplete
