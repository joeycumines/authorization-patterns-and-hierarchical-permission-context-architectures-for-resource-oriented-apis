module
public import AuthzProof.Freshness
public import AuthzProof.Prefix

/-! Freshness entry points beyond timestamp comparison: revision validity,
    token parsing/encoding, replica fencing, cache keys, restamping,
    non-repeating tokens and snapshot acceptance. Concrete reductions use the
    unedited generated definitions and independently written expected values. -/
@[expose] public section
open Aeneas.Bounded authz
namespace AuthzProof.FreshnessLaws
open AuthzProof
set_option maxRecDepth 10000

theorem choose_etag_none (proof_etag : name.Text) :
    freshness.choose_etag none proof_etag = .ok proof_etag := by
  simp [freshness.choose_etag, textClone]

theorem choose_etag_some_empty (value proof_etag : name.Text) (h : value.val = []) :
    freshness.choose_etag (some value) proof_etag = .ok proof_etag := by
  have hempty : name.Text.is_empty value = .ok true := by
    rw [textIsEmpty]; simp [h]
  simp [freshness.choose_etag, hempty, textClone]

theorem choose_etag_some_nonempty (value proof_etag : name.Text) (h : value.val ≠ []) :
    freshness.choose_etag (some value) proof_etag = .ok value := by
  have hempty : name.Text.is_empty value = .ok false := by
    rw [textIsEmpty]; simp [h]
  simp [freshness.choose_etag, hempty, textClone]

def chooseEtagSpec (session_etag : Option name.Text) (proof_etag : name.Text) : name.Text :=
  match session_etag with
  | none => proof_etag
  | some value => if value.val = [] then proof_etag else value

theorem choose_etag_spec (session_etag : Option name.Text) (proof_etag : name.Text) :
    freshness.choose_etag session_etag proof_etag =
      .ok (chooseEtagSpec session_etag proof_etag) := by
  cases session_etag with
  | none => exact choose_etag_none proof_etag
  | some value =>
    by_cases h : value.val = []
    · simp [chooseEtagSpec, h, choose_etag_some_empty value proof_etag h]
    · simp [chooseEtagSpec, h, choose_etag_some_nonempty value proof_etag h]

theorem is_empty_opt_text_none :
    freshness.is_empty_opt_text none = .ok false := rfl

theorem is_empty_opt_text_some (t : name.Text) :
    freshness.is_empty_opt_text (some t) = .ok (decide (t.val = [])) := by
  simp [freshness.is_empty_opt_text, textIsEmpty]

theorem restamp_success (proof : freshness.SharedProof) (session : freshness.SessionStamp)
    (subj tok etag : name.Text) (exp : freshness.Timestamp)
    (hsubj : session.subject_context = some subj)
    (htok : session.snapshot_token = some tok)
    (hs : subj.val ≠ []) (ht : tok.val ≠ [])
    (he : etag = chooseEtagSpec session.descriptor_etag proof.descriptor_etag)
    (he_ne : etag.val ≠ [])
    (hp : freshness.is_empty_opt_text proof.snapshot_token = .ok false)
    (hexp : freshness.Timestamp.earlier proof.proof_expiry session.session_expiry = .ok exp) :
    freshness.restamp proof session = .ok (some (subj, tok, etag, exp)) := by
  unfold freshness.restamp
  rw [hsubj, htok]
  have hs' : name.Text.is_empty subj = .ok false := by rw [textIsEmpty]; simp [hs]
  have ht' : name.Text.is_empty tok = .ok false := by rw [textIsEmpty]; simp [ht]
  have he_eq : freshness.choose_etag session.descriptor_etag proof.descriptor_etag = .ok etag := by
    rw [he, choose_etag_spec]
  have he' : name.Text.is_empty etag = .ok false := by rw [textIsEmpty]; simp [he_ne]
  have hclone : ∀ (t : name.Text), name.Text.Insts.CoreCloneClone.clone t = .ok t :=
    fun t => textClone t
  simp only [hs', ht', bind_ok, he_eq, he', hp, hexp, hclone, Bool.false_eq_true, ite_false]

theorem restamp_none_subject_empty (proof : freshness.SharedProof) (session : freshness.SessionStamp)
    (subj : name.Text) (hsubj : session.subject_context = some subj)
    (hs : subj.val = []) :
    freshness.restamp proof session = .ok none := by
  unfold freshness.restamp
  rw [hsubj]
  have hs' : name.Text.is_empty subj = .ok true := by rw [textIsEmpty]; simp [hs]
  cases session.snapshot_token with
  | none => rfl
  | some tok => simp [hs']

theorem restamp_none_token_empty (proof : freshness.SharedProof) (session : freshness.SessionStamp)
    (subj tok : name.Text) (hsubj : session.subject_context = some subj)
    (htok : session.snapshot_token = some tok) (hs : subj.val ≠ [])
    (ht : tok.val = []) :
    freshness.restamp proof session = .ok none := by
  unfold freshness.restamp
  rw [hsubj, htok]
  have hs' : name.Text.is_empty subj = .ok false := by rw [textIsEmpty]; simp [hs]
  have ht' : name.Text.is_empty tok = .ok true := by rw [textIsEmpty]; simp [ht]
  simp [hs', ht']

theorem restamp_none_etag_empty (proof : freshness.SharedProof) (session : freshness.SessionStamp)
    (subj tok : name.Text) (hsubj : session.subject_context = some subj)
    (htok : session.snapshot_token = some tok) (hs : subj.val ≠ [])
    (ht : tok.val ≠ []) (he : (chooseEtagSpec session.descriptor_etag proof.descriptor_etag).val = []) :
    freshness.restamp proof session = .ok none := by
  unfold freshness.restamp
  rw [hsubj, htok]
  have hs' : name.Text.is_empty subj = .ok false := by rw [textIsEmpty]; simp [hs]
  have ht' : name.Text.is_empty tok = .ok false := by rw [textIsEmpty]; simp [ht]
  have heq := choose_etag_spec session.descriptor_etag proof.descriptor_etag
  have he' : name.Text.is_empty (chooseEtagSpec session.descriptor_etag proof.descriptor_etag) = .ok true := by
    rw [textIsEmpty]; simp [he]
  simp only [hs', ht', bind_ok, heq, he', Bool.false_eq_true, ite_false, ite_true]

theorem restamp_none_proof_token_empty (proof : freshness.SharedProof) (session : freshness.SessionStamp)
    (subj tok ptok : name.Text) (hsubj : session.subject_context = some subj)
    (htok : session.snapshot_token = some tok) (hs : subj.val ≠ [])
    (ht : tok.val ≠ []) (he : (chooseEtagSpec session.descriptor_etag proof.descriptor_etag).val ≠ [])
    (hp : proof.snapshot_token = some ptok) (hpt : ptok.val = []) :
    freshness.restamp proof session = .ok none := by
  unfold freshness.restamp
  rw [hsubj, htok]
  have hs' : name.Text.is_empty subj = .ok false := by rw [textIsEmpty]; simp [hs]
  have ht' : name.Text.is_empty tok = .ok false := by rw [textIsEmpty]; simp [ht]
  have heq := choose_etag_spec session.descriptor_etag proof.descriptor_etag
  have he' : name.Text.is_empty (chooseEtagSpec session.descriptor_etag proof.descriptor_etag) = .ok false := by
    rw [textIsEmpty]; simp [he]
  have hp' : freshness.is_empty_opt_text proof.snapshot_token = .ok true := by
    rw [hp]
    have : name.Text.is_empty ptok = .ok true := by rw [textIsEmpty]; simp [hpt]
    simpa [freshness.is_empty_opt_text] using this
  simp only [hs', ht', bind_ok, heq, he', hp', Bool.false_eq_true, ite_false, ite_true]

-- ------------------------------------------------------------------
-- Non-repeating snapshot token check

private theorem index_of_drop_cons (seen : Slice name.Text) (i : Std.Usize)
    (x : name.Text) (rest : List name.Text)
    (hdrop : seen.val.drop i.val = x :: rest) :
    Slice.index_usize seen i = .ok x := by
  have hhead : seen.val[i.val]? = some x := by
    rw [← List.head?_drop, hdrop]
    rfl
  obtain ⟨hlt, heq⟩ := List.getElem?_eq_some_iff.mp hhead
  unfold Slice.index_usize
  rw [dite_eq_left_of_eq_true (eq_true hlt)]
  exact congrArg (fun y => Result.ok y) heq

private theorem body_done_true (seen : Slice name.Text) (candidate : name.Text) (i : Std.Usize)
    (h : ¬ i.val < seen.val.length) :
    freshness.non_repeating_loop.body seen candidate i = .ok (.done true) := by
  unfold freshness.non_repeating_loop.body
  have hlt : ¬ i < Slice.len seen := by
    show ¬ i.val < seen.val.length
    exact h
  simp only [hlt, ite_false]

private theorem body_done_false (seen : Slice name.Text) (candidate : name.Text) (i : Std.Usize)
    (hdrop : seen.val.drop i.val = candidate :: (seen.val.drop (i.val + 1))) :
    freshness.non_repeating_loop.body seen candidate i = .ok (.done false) := by
  let rest := seen.val.drop (i.val + 1)
  have hlt : i.val < seen.val.length := by
    have hl := congrArg List.length hdrop
    simp at hl
    omega
  have hcond : i < Slice.len seen := by
    show i.val < seen.val.length
    exact hlt
  have hidx : Slice.index_usize seen i = .ok candidate :=
    index_of_drop_cons seen i candidate rest hdrop
  have hcmp : name.Text.Insts.CoreCmpPartialEqText.eq candidate candidate = .ok true := by
    have := textEquality candidate candidate
    simpa using this
  unfold freshness.non_repeating_loop.body
  simp only [hcond, ite_true, bind_ok, hidx, hcmp, ite_true]

private theorem body_cont (seen : Slice name.Text) (candidate x : name.Text) (rest : List name.Text)
    (i : Std.Usize) (hdrop : seen.val.drop i.val = x :: rest)
    (hx : x ≠ candidate) :
    ∃ j : Std.Usize, j.val = i.val + 1 ∧
      freshness.non_repeating_loop.body seen candidate i = Result.ok (.cont j) := by
  have hlt : i.val < seen.val.length := by
    have hl := congrArg List.length hdrop
    simp at hl
    omega
  have hbound : i.val + 1 < UScalarTy.Usize.size := by
    have := seen.bound; omega
  let j : Std.Usize := ⟨i.val + 1, hbound⟩
  have hidx : Slice.index_usize seen i = .ok x := index_of_drop_cons seen i x rest hdrop
  have hcmp : name.Text.Insts.CoreCmpPartialEqText.eq x candidate = .ok false := by
    have := textEquality x candidate
    simpa [hx] using this
  have hsum : i + (⟨1, by decide⟩ : Std.Usize) = Result.ok j := UScalar.add_of_lt i _ hbound
  refine ⟨j, rfl, ?_⟩
  unfold freshness.non_repeating_loop.body
  have hcond : i < Slice.len seen := by
    show i.val < seen.val.length
    exact hlt
  simp only [hcond, ite_true, bind_ok, hidx, hcmp, hsum, Bool.false_eq_true, ite_false]

private theorem non_repeating_loop_spec_aux (seen : Slice name.Text) (candidate : name.Text) :
    ∀ (rest : List name.Text) (i : Std.Usize), i.val ≤ seen.val.length →
      seen.val.drop i.val = rest →
      ∃ n, n ≤ UScalarTy.Usize.size - i.val ∧
        Runs (freshness.non_repeating_loop.body seen candidate) i n
          (.ok (decide (∀ x ∈ rest, x ≠ candidate))) := by
  intro rest
  induction rest with
  | nil =>
    intro i hi hdrop
    have hlen : i.val = seen.val.length := by
      have h := List.drop_eq_nil_iff.mp hdrop
      omega
    have hbody : freshness.non_repeating_loop.body seen candidate i = .ok (.done true) := by
      apply body_done_true
      omega
    refine ⟨1, by
      have hs : i.val < UScalarTy.Usize.size := by
        rw [hlen]; exact seen.bound
      show (1 : Nat) ≤ UScalarTy.Usize.size - i.val
      omega, ?_⟩
    have hdec : decide (∀ x ∈ ([] : List name.Text), x ≠ candidate) = true := by simp
    exact .done (by simpa [hdec] using hbody)
  | cons x rest ih =>
    intro i hi hdrop
    have hlen : i.val < seen.val.length := by
      have hl := congrArg List.length hdrop
      simp at hl
      omega
    have hdrop1 : seen.val.drop (i.val + 1) = rest := by
      have htail := congrArg List.tail hdrop
      rw [List.tail_drop] at htail
      simpa using htail
    by_cases hx : x = candidate
    · have hdec : decide (∀ y ∈ x :: rest, y ≠ candidate) = false := by simp [hx]
      have hbody : freshness.non_repeating_loop.body seen candidate i = .ok (.done false) := by
        apply body_done_false
        rw [hdrop, hdrop1, hx]
      refine ⟨1, by
        have hs := seen.bound
        show (1 : Nat) ≤ UScalarTy.Usize.size - i.val
        omega, ?_⟩
      exact .done (by rw [hdec]; exact hbody)
    · obtain ⟨j, hj, hbody⟩ := body_cont seen candidate x rest i hdrop hx
      have hdropj : seen.val.drop j.val = rest := by rw [hj]; exact hdrop1
      obtain ⟨n, hn, run⟩ := ih j (by omega) hdropj
      have hdec : decide (∀ y ∈ x :: rest, y ≠ candidate) =
          decide (∀ y ∈ rest, y ≠ candidate) := by simp [hx]
      refine ⟨n + 1, ?_, ?_⟩
      · have hs := seen.bound
        show n + 1 ≤ UScalarTy.Usize.size - i.val
        omega
      · rw [hdec]
        exact .cont hbody run

theorem non_repeating_loop (seen : Slice name.Text) (candidate : name.Text)
    (i : Std.Usize) (hi : i.val ≤ seen.val.length) :
    freshness.non_repeating_loop seen candidate i =
      .ok (decide (∀ x ∈ seen.val.drop i.val, x ≠ candidate)) := by
  obtain ⟨n, hn, run⟩ := non_repeating_loop_spec_aux seen candidate (seen.val.drop i.val) i hi rfl
  exact run.iterate_eq hn

theorem non_repeating_exact (seen : Slice name.Text) (candidate : name.Text) :
    ∃ b, freshness.non_repeating seen candidate = .ok b ∧
      (b = true ↔ candidate.val ≠ [] ∧ ∀ x ∈ seen.val, x ≠ candidate) := by
  unfold freshness.non_repeating
  by_cases hne : candidate.val = []
  · have h_empty : name.Text.is_empty candidate = .ok true := by rw [textIsEmpty]; simp [hne]
    refine ⟨false, by simp [h_empty], ?_⟩
    simp [hne]
  · have h_empty : name.Text.is_empty candidate = .ok false := by rw [textIsEmpty]; simp [hne]
    have hloop := non_repeating_loop seen candidate ⟨0, by decide⟩ (Nat.zero_le _)
    simp only [h_empty, bind_ok, List.drop_zero] at hloop ⊢
    refine ⟨decide (∀ x ∈ seen.val, x ≠ candidate), hloop, ?_⟩
    by_cases hall : ∀ x ∈ seen.val, x ≠ candidate <;> simp [hne, hall]

-- ------------------------------------------------------------------
-- Snapshot acceptance

theorem accept_snapshot_eval (floor : Option name.Text) (source : freshness.Source)
    (sent : name.Text) :
    freshness.accept_snapshot floor source sent =
      (match freshness.Source.fence source floor with
       | Result.ok (core.result.Result.Ok token) =>
           name.Text.Insts.CoreCmpPartialEqText.eq sent token
       | Result.ok (core.result.Result.Err _) => Result.ok false
       | Result.fail e => Result.fail e
       | Result.exhausted => Result.exhausted) := by
  unfold freshness.accept_snapshot
  cases h : freshness.Source.fence source floor with
  | ok r => cases r <;> rfl
  | fail e => rfl
  | exhausted => rfl

theorem accept_snapshot_ok_iff (floor : Option name.Text) (source : freshness.Source)
    (sent : name.Text) (token : name.Text)
    (h : freshness.Source.fence source floor = .ok (.Ok token)) :
    freshness.accept_snapshot floor source sent = .ok (decide (sent = token)) := by
  rw [accept_snapshot_eval, h]
  exact textEquality sent token

theorem accept_snapshot_refused (floor : Option name.Text) (source : freshness.Source)
    (sent : name.Text) (error : freshness.FenceError)
    (h : freshness.Source.fence source floor = .ok (.Err error)) :
    freshness.accept_snapshot floor source sent = .ok false := by
  rw [accept_snapshot_eval, h]

-- ------------------------------------------------------------------
-- Session-independent shared cache keys

theorem cache_key_none_of_service (k : freshness.CacheKey) (h : k.service = none) :
    freshness.CacheKey.build k = .ok none := by
  simp [freshness.CacheKey.build, h]

theorem cache_key_none_of_etag (k : freshness.CacheKey) (h : k.descriptor_etag = none) :
    freshness.CacheKey.build k = .ok none := by
  cases hs : k.service <;> simp [freshness.CacheKey.build, hs, h]

theorem cache_key_none_of_authority (k : freshness.CacheKey) (h : k.authority = none) :
    freshness.CacheKey.build k = .ok none := by
  cases hs : k.service <;> cases he : k.descriptor_etag <;>
    simp [freshness.CacheKey.build, hs, he, h]

theorem cache_key_none_of_epoch (k : freshness.CacheKey) (h : k.epoch = none) :
    freshness.CacheKey.build k = .ok none := by
  cases hs : k.service <;> cases he : k.descriptor_etag <;> cases ha : k.authority <;>
    simp [freshness.CacheKey.build, hs, he, ha, h]

theorem cache_key_none_of_dependency (k : freshness.CacheKey)
    (h : k.dependency_revision = none) :
    freshness.CacheKey.build k = .ok none := by
  cases hs : k.service <;> cases he : k.descriptor_etag <;> cases ha : k.authority <;>
    cases hp : k.epoch <;> simp [freshness.CacheKey.build, hs, he, ha, hp, h]

theorem cache_key_none_of_principal (k : freshness.CacheKey) (h : k.principal = none) :
    freshness.CacheKey.build k = .ok none := by
  cases hs : k.service <;> cases he : k.descriptor_etag <;> cases ha : k.authority <;>
    cases hp : k.epoch <;> cases hd : k.dependency_revision <;>
    simp [freshness.CacheKey.build, hs, he, ha, hp, hd, h]

theorem cache_key_none_of_digest (k : freshness.CacheKey) (h : k.claims_digest = none) :
    freshness.CacheKey.build k = .ok none := by
  cases hs : k.service <;> cases he : k.descriptor_etag <;> cases ha : k.authority <;>
    cases hp : k.epoch <;> cases hd : k.dependency_revision <;> cases hr : k.principal <;>
    simp [freshness.CacheKey.build, hs, he, ha, hp, hd, hr, h]

theorem cache_key_none_of_anchor (k : freshness.CacheKey) (h : k.anchor = none) :
    freshness.CacheKey.build k = .ok none := by
  cases hs : k.service <;> cases he : k.descriptor_etag <;> cases ha : k.authority <;>
    cases hp : k.epoch <;> cases hd : k.dependency_revision <;> cases hr : k.principal <;>
    cases hg : k.claims_digest <;>
    simp [freshness.CacheKey.build, hs, he, ha, hp, hd, hr, hg, h]

theorem cache_key_none_of_profile (k : freshness.CacheKey) (h : k.profile = none) :
    freshness.CacheKey.build k = .ok none := by
  cases hs : k.service <;> cases he : k.descriptor_etag <;> cases ha : k.authority <;>
    cases hp : k.epoch <;> cases hd : k.dependency_revision <;> cases hr : k.principal <;>
    cases hg : k.claims_digest <;> cases hn : k.anchor <;>
    simp [freshness.CacheKey.build, hs, he, ha, hp, hd, hr, hg, hn, h]

-- ------------------------------------------------------------------
-- Concrete reductions

private def txt (bytes : List Nat) (fits : bytes.length < UScalarTy.Usize.size := by decide)
    (byteRange : ∀ x ∈ bytes, x < 256 := by decide) : name.Text :=
  (Str.ofBytes bytes fits byteRange).bytes

private def t50 : freshness.Timestamp := ⟨⟨50, by decide⟩, ⟨0, by decide⟩⟩
private def t100 : freshness.Timestamp := ⟨⟨100, by decide⟩, ⟨0, by decide⟩⟩

private def proofExample : freshness.SharedProof :=
  ⟨some (txt [118, 49, 58, 97, 58, 49, 58, 49]), txt [101, 116, 97, 103], t100⟩

private def sessionEarly : freshness.SessionStamp :=
  ⟨some (txt [115, 117, 98, 106, 101, 99, 116]), some (txt [116, 111, 107]),
   some (txt [101, 116, 97, 103]), t50⟩

private theorem restamp_early_reduce :
    freshness.restamp proofExample sessionEarly =
      .ok (some (txt [115, 117, 98, 106, 101, 99, 116], txt [116, 111, 107],
        txt [101, 116, 97, 103], t50)) := rfl

private def sessionLate : freshness.SessionStamp :=
  ⟨some (txt [115, 117, 98, 106, 101, 99, 116]), some (txt [116, 111, 107]),
   some (txt [101, 116, 97, 103]), t100⟩

private theorem restamp_missing_subject_reduce :
    freshness.restamp proofExample
      ⟨none, some (txt [116, 111, 107]), some (txt [101, 116, 97, 103]), t50⟩ =
    .ok none := rfl

private theorem restamp_empty_subject_reduce :
    freshness.restamp proofExample
      ⟨some (txt []), some (txt [116, 111, 107]), some (txt [101, 116, 97, 103]), t50⟩ =
    .ok none := rfl

private theorem restamp_empty_proof_token_reduce :
    freshness.restamp ⟨some (txt []), txt [101, 116, 97, 103], t100⟩ sessionEarly =
    .ok none := rfl

private def revA12 : freshness.Revision :=
  ⟨txt [97], ⟨1, by decide⟩, ⟨2, by decide⟩⟩

private def replicaA12 : freshness.Source :=
  .Replica revA12 ⟨1, by decide⟩ false true

private def tokenA12 : name.Text := txt [118, 49, 58, 97, 58, 49, 58, 50]

private theorem accept_snapshot_match_reduce :
    freshness.accept_snapshot none replicaA12 tokenA12 = .ok true := rfl

private theorem accept_snapshot_mismatch_reduce :
    freshness.accept_snapshot none replicaA12 (txt [118, 49, 58, 97, 58, 49, 58, 51]) =
    .ok false := rfl

private theorem accept_snapshot_malformed_floor_reduce :
    freshness.accept_snapshot (some (txt [98, 97, 100])) replicaA12 tokenA12 = .ok false := rfl

private def seenAB : Slice name.Text := ⟨[txt [97], txt [98]], by decide⟩

private theorem non_repeating_absent_reduce :
    freshness.non_repeating seenAB (txt [99]) = .ok true := rfl

private theorem non_repeating_present_reduce :
    freshness.non_repeating seenAB (txt [97]) = .ok false := rfl

private theorem non_repeating_empty_reduce :
    freshness.non_repeating seenAB (txt []) = .ok false := rfl

private def anchorCA : name.Name :=
  ⟨⟨[txt [99, 111, 109, 112, 97, 110, 105, 101, 115], txt [65]], by decide⟩⟩

private def fullKey : freshness.CacheKey :=
  ⟨some (txt [119, 105, 100, 103, 101, 116, 115, 46, 101, 120, 97, 109, 112, 108, 101]),
   some (txt [34, 101, 34]), some (txt [97]), some (⟨1, by decide⟩), some (⟨2, by decide⟩),
   some (txt [97, 108, 105, 99, 101]), some (txt [100]), some anchorCA,
   some (txt [83, 99, 111, 112, 101, 100, 67, 108, 97, 105, 109, 115])⟩

private def expectedKey : name.Text :=
  txt [124, 115, 101, 114, 118, 105, 99, 101, 61, 49, 53, 58, 119, 105, 100, 103,
       101, 116, 115, 46, 101, 120, 97, 109, 112, 108, 101, 124, 101, 116, 97, 103,
       61, 51, 58, 34, 101, 34, 124, 97, 117, 116, 104, 111, 114, 105, 116, 121, 61,
       49, 58, 97, 124, 110, 61, 49, 59, 124, 110, 61, 50, 59, 124, 112, 114, 105,
       110, 99, 105, 112, 97, 108, 61, 53, 58, 97, 108, 105, 99, 101, 124, 100, 105,
       103, 101, 115, 116, 61, 49, 58, 100, 124, 97, 110, 99, 104, 111, 114, 61, 50,
       58, 57, 58, 99, 111, 109, 112, 97, 110, 105, 101, 115, 49, 58, 65, 124, 83,
       99, 111, 112, 101, 100, 67, 108, 97, 105, 109, 115]

private theorem cache_key_full_reduce :
    freshness.CacheKey.build fullKey = .ok (some expectedKey) := rfl

private theorem cache_key_missing_epoch_reduce :
    freshness.CacheKey.build ⟨fullKey.service, fullKey.descriptor_etag, fullKey.authority,
      none, fullKey.dependency_revision, fullKey.principal, fullKey.claims_digest,
      fullKey.anchor, fullKey.profile⟩ = .ok none := rfl

#print axioms choose_etag_spec
#print axioms restamp_success
#print axioms restamp_early_reduce
#print axioms non_repeating_exact
#print axioms non_repeating_absent_reduce
#print axioms accept_snapshot_eval
#print axioms accept_snapshot_match_reduce
#print axioms cache_key_none_of_profile
#print axioms cache_key_full_reduce


-- ------------------------------------------------------------------
-- Revision validity and token codec laws

private theorem decide_revision_bound (r : freshness.Revision) :
    decide (r.counter <= (⟨9007199254740991, by decide⟩ : Std.U64)) =
      decide (r.counter.val ≤ 9007199254740991) := by
  by_cases h : r.counter.val ≤ 9007199254740991
  · have h1 : r.counter <= (⟨9007199254740991, by decide⟩ : Std.U64) := h
    rw [decide_eq_true h1, decide_eq_true h]
  · have h1 : ¬ r.counter <= (⟨9007199254740991, by decide⟩ : Std.U64) := h
    rw [decide_eq_false h1, decide_eq_false h]

theorem revision_valid_eval (r : freshness.Revision) :
    freshness.Revision.valid r =
      (match freshness.authority_valid r.authority with
       | .ok true =>
         if r.epoch > (⟨0, by decide⟩ : Std.U64) then
           (match freshness.max_safe with
            | .ok m => if r.epoch <= m then .ok (decide (r.counter.val ≤ 9007199254740991))
                       else .ok false
            | .fail e => .fail e
            | .exhausted => .exhausted)
         else .ok false
       | .ok false => .ok false
       | .fail e => .fail e
       | .exhausted => .exhausted) := by
  unfold freshness.Revision.valid
  rw [show name.Text.as_bytes r.authority = .ok r.authority from rfl]
  simp only [bind_ok]
  cases h : freshness.authority_valid r.authority with
  | ok b =>
    simp only [bind_ok]
    cases b with
    | false => rfl
    | true =>
      simp only [ite_true]
      by_cases he : r.epoch > (⟨0, by decide⟩ : Std.U64)
      · simp only [he, ite_true]
        have hmax : freshness.max_safe =
            .ok (⟨9007199254740991, by decide⟩ : Std.U64) := rfl
        rw [hmax]
        simp only [bind_ok]
        by_cases hle : r.epoch <= (⟨9007199254740991, by decide⟩ : Std.U64)
        · simp only [hle, ite_true, decide_revision_bound]
        · simp only [hle, ite_false]
      · simp only [he, ite_false]
  | fail e => rfl
  | exhausted => rfl

theorem revision_valid_exact (r : freshness.Revision) (b : Bool)
    (hauth : freshness.authority_valid r.authority = .ok b) :
    ∃ out, freshness.Revision.valid r = .ok out ∧
      (out = true ↔ b = true ∧ 0 < r.epoch.val ∧
        r.epoch.val ≤ 9007199254740991 ∧ r.counter.val ≤ 9007199254740991) := by
  rw [revision_valid_eval, hauth]
  cases b with
  | false => exact ⟨false, rfl, by simp⟩
  | true =>
    by_cases he : r.epoch > (⟨0, by decide⟩ : Std.U64)
    · have hepos : 0 < r.epoch.val := he
      have hmax : freshness.max_safe =
          .ok (⟨9007199254740991, by decide⟩ : Std.U64) := rfl
      simp only [he, ite_true, hmax]
      by_cases hle : r.epoch <= (⟨9007199254740991, by decide⟩ : Std.U64)
      · have hle' : r.epoch.val ≤ 9007199254740991 := hle
        by_cases hc : r.counter.val ≤ 9007199254740991
        · have hct : decide (r.counter.val ≤ 9007199254740991) = true := decide_eq_true hc
          exact ⟨true, by simp only [hle, ite_true, hct],
            by simp [hepos, hle', hc]⟩
        · have hct : decide (r.counter.val ≤ 9007199254740991) = false := decide_eq_false hc
          exact ⟨false, by simp only [hle, ite_true, hct],
            by simp [hc]⟩
      · have hle' : ¬ r.epoch.val ≤ 9007199254740991 := hle
        exact ⟨false, by simp only [hle, ite_false], by simp [hle']⟩
    · have hepos : ¬ 0 < r.epoch.val := he
      simp only [he, ite_false]
      exact ⟨false, rfl, by simp [hepos]⟩

private def validRev : freshness.Revision :=
  ⟨txt [97, 117, 116, 104], ⟨1, by decide⟩, ⟨0, by decide⟩⟩

private def zeroEpochRev : freshness.Revision :=
  ⟨txt [97], ⟨0, by decide⟩, ⟨0, by decide⟩⟩

private def hugeCounterRev : freshness.Revision :=
  ⟨txt [97], ⟨1, by decide⟩, ⟨9007199254740992, by decide⟩⟩

private def spaceAuthorityRev : freshness.Revision :=
  ⟨txt [97, 32, 98], ⟨1, by decide⟩, ⟨0, by decide⟩⟩

private def lineSeparatorAuthorityRev : freshness.Revision :=
  ⟨txt [97, 226, 128, 168, 98], ⟨1, by decide⟩, ⟨0, by decide⟩⟩

private def verticalTabAuthorityRev : freshness.Revision :=
  ⟨txt [97, 11, 98], ⟨1, by decide⟩, ⟨0, by decide⟩⟩

private def nonBreakingAuthorityRev : freshness.Revision :=
  ⟨txt [97, 194, 160, 98], ⟨1, by decide⟩, ⟨0, by decide⟩⟩

private theorem revision_valid_ok_reduce :
    freshness.Revision.valid validRev = .ok true := rfl

private theorem revision_invalid_zero_epoch_reduce :
    freshness.Revision.valid zeroEpochRev = .ok false := rfl

private theorem revision_invalid_counter_reduce :
    freshness.Revision.valid hugeCounterRev = .ok false := rfl

private theorem revision_invalid_space_authority_reduce :
    freshness.Revision.valid spaceAuthorityRev = .ok false := rfl

private theorem revision_invalid_line_separator_reduce :
    freshness.Revision.valid lineSeparatorAuthorityRev = .ok false := rfl

private theorem revision_invalid_vertical_tab_reduce :
    freshness.Revision.valid verticalTabAuthorityRev = .ok false := rfl

private theorem revision_invalid_nbsp_reduce :
    freshness.Revision.valid nonBreakingAuthorityRev = .ok false := rfl

#print axioms revision_valid_exact
#print axioms revision_valid_ok_reduce
#print axioms revision_invalid_line_separator_reduce

-- ------------------------------------------------------------------
-- Source fencing laws and concrete boundary reductions

theorem fence_replica_invalid_revision (revision : freshness.Revision)
    (currentEpoch : Std.U64) (retired placeable : Bool) (floor : Option name.Text)
    (hvalid : freshness.Revision.valid revision = .ok false) :
    freshness.Source.fence (.Replica revision currentEpoch retired placeable) floor =
      .ok (.Err .InvalidSource) := by
  unfold freshness.Source.fence
  simp only [hvalid, bind_ok]
  simp

theorem fence_replica_none_ok (revision : freshness.Revision) (currentEpoch : Std.U64)
    (retired placeable : Bool) (token : name.Text)
    (hvalid : freshness.Revision.valid revision = .ok true)
    (hret : retired = false) (hlag : ¬ revision.epoch < currentEpoch)
    (htok : freshness.Revision.token revision = .ok (some token)) :
    freshness.Source.fence (.Replica revision currentEpoch retired placeable) none =
      .ok (.Ok token) := by
  unfold freshness.Source.fence
  simp only [hvalid, bind_ok, hret, Bool.false_eq_true, ite_false]
  simp only [hlag, ite_false, bind_ok, htok, ite_true]

theorem fence_replica_none_retired (revision : freshness.Revision) (currentEpoch : Std.U64)
    (placeable : Bool) (hvalid : freshness.Revision.valid revision = .ok true) :
    freshness.Source.fence (.Replica revision currentEpoch true placeable) none =
      .ok (.Err .Unavailable) := by
  unfold freshness.Source.fence
  simp only [hvalid, bind_ok]
  simp

theorem fence_replica_none_lagging (revision : freshness.Revision) (currentEpoch : Std.U64)
    (retired placeable : Bool) (hvalid : freshness.Revision.valid revision = .ok true)
    (hret : retired = false) (hlag : revision.epoch < currentEpoch) :
    freshness.Source.fence (.Replica revision currentEpoch retired placeable) none =
      .ok (.Err .Unavailable) := by
  unfold freshness.Source.fence
  simp only [hvalid, bind_ok, hret, Bool.false_eq_true, ite_false]
  simp [hlag]

theorem fence_replica_malformed_floor (revision : freshness.Revision)
    (currentEpoch : Std.U64) (retired placeable : Bool) (text : name.Text)
    (hvalid : freshness.Revision.valid revision = .ok true)
    (htext : text.val ≠ [])
    (hparse : freshness.Revision.parse_token text = .ok none) :
    freshness.Source.fence (.Replica revision currentEpoch retired placeable) (some text) =
      .ok (.Err .InvalidFloor) := by
  unfold freshness.Source.fence
  simp only [hvalid, bind_ok]
  have hempty : name.Text.is_empty text = .ok false := by rw [textIsEmpty]; simp [htext]
  simp only [hempty, Bool.false_eq_true, ite_false, bind_ok, hparse]
  rfl

theorem fence_replica_empty_floor_ok (revision : freshness.Revision) (currentEpoch : Std.U64)
    (retired placeable : Bool) (text token : name.Text)
    (hvalid : freshness.Revision.valid revision = .ok true)
    (htext : text.val = [])
    (hret : retired = false) (hlag : ¬ revision.epoch < currentEpoch)
    (htok : freshness.Revision.token revision = .ok (some token)) :
    freshness.Source.fence (.Replica revision currentEpoch retired placeable) (some text) =
      .ok (.Ok token) := by
  have hempty : name.Text.is_empty text = .ok true := by rw [textIsEmpty]; simp [htext]
  unfold freshness.Source.fence
  simp only [hvalid, bind_ok]
  simp only [hempty, ite_true, bind_ok, hret, Bool.false_eq_true, ite_false]
  simp only [hlag, ite_false, bind_ok, htok]

-- Concrete fencing scenarios (independently derived from §3.8 and §3.5).

private def revA2_5 : freshness.Revision :=
  ⟨txt [97], ⟨2, by decide⟩, ⟨5, by decide⟩⟩

private def revA2_4 : freshness.Revision :=
  ⟨txt [97], ⟨2, by decide⟩, ⟨4, by decide⟩⟩

private def revA1_9 : freshness.Revision :=
  ⟨txt [97], ⟨1, by decide⟩, ⟨9, by decide⟩⟩

private def revA2_6 : freshness.Revision :=
  ⟨txt [97], ⟨2, by decide⟩, ⟨6, by decide⟩⟩

private def revA3_0 : freshness.Revision :=
  ⟨txt [97], ⟨3, by decide⟩, ⟨0, by decide⟩⟩

private def revOther9_9 : freshness.Revision :=
  ⟨txt [111, 116, 104, 101, 114], ⟨9, by decide⟩, ⟨9, by decide⟩⟩

private def tokA25 : name.Text := txt [118, 49, 58, 97, 58, 50, 58, 53]

private def tokA24 : name.Text := txt [118, 49, 58, 97, 58, 50, 58, 52]

private def tokA19 : name.Text := txt [118, 49, 58, 97, 58, 49, 58, 57]

private def tokA26 : name.Text := txt [118, 49, 58, 97, 58, 50, 58, 54]

private def tokA30 : name.Text := txt [118, 49, 58, 97, 58, 51, 58, 48]

private def tokOther99 : name.Text := txt [118, 49, 58, 111, 116, 104, 101, 114, 58, 57, 58, 57]

private def replicaPlaceable : freshness.Source :=
  .Replica revA2_5 ⟨2, by decide⟩ false true

private def replicaUnplaceable : freshness.Source :=
  .Replica revA2_5 ⟨2, by decide⟩ false false

private def replicaRetired : freshness.Source :=
  .Replica revA2_5 ⟨2, by decide⟩ true true

private def replicaLagging : freshness.Source :=
  .Replica revA2_5 ⟨3, by decide⟩ false true

private def replicaInvalid : freshness.Source :=
  .Replica zeroEpochRev ⟨0, by decide⟩ false true

private def badText : name.Text := txt [98, 97, 100]

private theorem fence_ok_none_reduce :
    freshness.Source.fence replicaPlaceable none = .ok (.Ok tokA25) := rfl

private theorem fence_ok_older_counter_reduce :
    freshness.Source.fence replicaPlaceable (some tokA24) = .ok (.Ok tokA25) := rfl

private theorem fence_ok_older_epoch_reduce :
    freshness.Source.fence replicaPlaceable (some tokA19) = .ok (.Ok tokA25) := rfl

private theorem fence_ok_foreign_authority_reduce :
    freshness.Source.fence replicaPlaceable (some tokOther99) = .ok (.Ok tokA25) := rfl

private theorem fence_floor_counter_ahead_reduce :
    freshness.Source.fence replicaPlaceable (some tokA26) = .ok (.Err .Unavailable) := rfl

private theorem fence_floor_epoch_ahead_reduce :
    freshness.Source.fence replicaPlaceable (some tokA30) = .ok (.Err .Unavailable) := rfl

private theorem fence_malformed_floor_reduce :
    freshness.Source.fence replicaPlaceable (some badText) = .ok (.Err .InvalidFloor) := rfl

private theorem fence_unplaceable_same_authority_reduce :
    freshness.Source.fence replicaUnplaceable (some tokA25) = .ok (.Err .Unavailable) := rfl

private theorem fence_unplaceable_foreign_authority_reduce :
    freshness.Source.fence replicaUnplaceable (some tokOther99) = .ok (.Ok tokA25) := rfl

private theorem fence_retired_none_reduce :
    freshness.Source.fence replicaRetired none = .ok (.Err .Unavailable) := rfl

private theorem fence_retired_malformed_floor_reduce :
    freshness.Source.fence replicaRetired (some badText) = .ok (.Err .InvalidFloor) := rfl

private theorem fence_lagging_none_reduce :
    freshness.Source.fence replicaLagging none = .ok (.Err .Unavailable) := rfl

private theorem fence_invalid_revision_reduce :
    freshness.Source.fence replicaInvalid none = .ok (.Err .InvalidSource) := rfl

private theorem fence_current_ignores_malformed_floor_reduce :
    freshness.Source.fence (.Current (txt [111, 112, 97, 113, 117, 101]))
      (some badText) = .ok (.Ok (txt [111, 112, 97, 113, 117, 101])) := rfl

#print axioms fence_replica_invalid_revision
#print axioms fence_replica_none_ok
#print axioms fence_replica_malformed_floor
#print axioms fence_ok_none_reduce
#print axioms fence_malformed_floor_reduce

end AuthzProof.FreshnessLaws
