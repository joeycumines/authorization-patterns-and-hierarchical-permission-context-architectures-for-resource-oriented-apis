module
public import AuthzProof.FieldPaths
public import AuthzProof.IndexedReads

/-! The path, its captures, the query string and a field path split on
    different raw bytes. Validate each piece without ever decoding a
    separator first. The end position counts as a final split, even
    after a trailing separator. -/
@[expose] public section
open Aeneas.Bounded authz
namespace AuthzProof.Transcoding
open Gives SchemaRules

abbrev Section (σ : Type) := Bool → List Std.U8 → σ → Option σ → Prop

inductive Sections (part : Section σ) : List (List Std.U8) → σ → Option σ → Prop
  | nil : Sections part [] s (some s)
  | fail : part xs.isEmpty x s none → Sections part (x::xs) s none
  | next : part xs.isEmpty x s (some t) → Sections part xs t out → Sections part (x::xs) s out

inductive Separated (atPos : σ → Std.Usize → Std.Usize → κ)
    (encode : Option σ → γ) (next : Std.Usize) : ControlFlow κ γ → Option σ → Prop
  | failed : Separated atPos encode next (.done (encode none)) none
  | added : Separated atPos encode next (.cont (atPos t next next)) (some t)

structure SplitLaw (raw : Slice Std.U8) (sep : Std.U8) (part : Section σ)
    (atPos : σ → Std.Usize → Std.Usize → κ) (encode : Option σ → γ)
    (body : κ → Result (ControlFlow κ γ)) (inv : Nat → σ → Prop) : Prop where
  skip : ∀ s start i j x, inv start.val s → start.val ≤ i.val → raw.val[i.val]? = some x →
    j.val = i.val + 1 → x ≠ sep → body (atPos s start i) = .ok (.cont (atPos s start j))
  split : ∀ s start i j, inv start.val s → start.val ≤ i.val → j.val = i.val + 1 →
    (i.val = raw.val.length ∨ raw.val[i.val]? = some sep) →
    let chunk := (raw.val.drop start.val).take (i.val-start.val)
    let parse := part (decide (i.val = raw.val.length)) chunk s
    Gives (Separated atPos encode j) (body (atPos s start i)) parse ∧
      ∀ t, parse (some t) → inv j.val t
  finish : ∀ s i, inv i.val s → i.val = raw.val.length+1 →
    body (atPos s i i) = .ok (.done (encode (some s)))

theorem SplitLaw.exact {raw sep} {part : Section σ} {atPos : σ → Std.Usize → Std.Usize → κ}
    {encode : Option σ → γ} {body inv}
    (law : SplitLaw raw sep part atPos encode body inv)
    (initial : σ) (start : inv 0 initial) {fuel} (room : raw.val.length + 1 < fuel)
    (safe : raw.val.length + 1 < UScalarTy.Usize.size) :
    Gives (fun r v => r = encode v)
      (iterate body fuel (atPos initial ⟨0,by decide⟩ ⟨0,by decide⟩))
      (Sections part (raw.val.splitOn sep) initial) := by
  suffices scan : ∀ (xs cur : List Std.U8) (s : σ) (lo i : Std.Usize) (n : Nat),
      raw.val.drop lo.val = cur ++ xs → lo.val ≤ raw.val.length →
      i.val = lo.val + cur.length → sep ∉ cur → inv lo.val s → xs.length+1 < n →
      Gives (fun r v => r = encode v) (iterate body n (atPos s lo i))
        (Sections part ((cur ++ xs).splitOn sep) s) from
    scan raw.val [] initial ⟨0,by decide⟩ ⟨0,by decide⟩ fuel rfl (Nat.zero_le _) rfl (by simp) start room
  intro xs
  induction xs with
  | nil =>
    intro cur s lo i n suffix le position clean valid budget
    have len := congrArg List.length suffix
    simp only [List.length_drop,List.append_nil] at len
    have last : i.val = raw.val.length := by omega
    let j : Std.Usize := ⟨i.val+1,by omega⟩
    obtain ⟨⟨flow,v,call,view,only⟩,kept⟩ := law.split s lo i j valid (by omega) rfl (.inl last)
    have chunk : (raw.val.drop lo.val).take (i.val-lo.val) = cur := by
      rw [suffix,List.append_nil,show i.val-lo.val = cur.length by omega,List.take_length]
    rw [chunk,decide_eq_true last] at only kept
    rw [List.append_nil,List.splitOn_eq_singleton clean]
    cases n with
    | zero => omega
    | succ n =>
      have step := (only _).mpr rfl
      cases view with
      | failed =>
        refine ⟨_,_,iterate_done call,rfl,fun r => ⟨?_,fun e => e.symm ▸ .fail step⟩⟩
        intro h;cases h with
        | fail => rfl
        | next more _ => cases (only _).mp more
      | @added t =>
        cases n with
        | zero => omega
        | succ n =>
          have done := law.finish t j (kept t step) (by simp [j,last])
          refine ⟨_,_,(iterate_step call).trans (iterate_done done),rfl,fun r =>
            ⟨?_,fun e => e.symm ▸ .next step .nil⟩⟩
          intro h;cases h with
          | fail bad => cases (only _).mp bad
          | next more rest => cases (only _).mp more;cases rest;rfl
  | cons x xs ih =>
    intro cur s lo i n suffix le position clean valid budget
    have len := congrArg List.length suffix
    simp only [List.length_drop,List.length_append,List.length_cons] at len budget
    have lt : i.val < raw.val.length := by omega
    have head : raw.val.drop i.val = x::xs := by
      rw [position,← List.drop_drop,suffix,List.drop_append_length]
    have here : raw.val[i.val]? = some x := by
      rw [List.drop_eq_getElem_cons lt] at head
      rw [List.getElem?_eq_getElem lt,(List.cons.inj head).1]
    let j : Std.Usize := ⟨i.val+1,by omega⟩
    cases n with
    | zero => omega
    | succ n =>
      by_cases splitNow : x = sep
      case neg =>
        rw [iterate_step (law.skip s lo i j x valid (by omega) here rfl splitNow)]
        simpa only [List.append_assoc,List.singleton_append] using
          ih (cur ++ [x]) s lo j n (by simpa using suffix) le
            (by simp [j,position,Nat.add_assoc]) (by simp [clean,Ne.symm splitNow]) valid (by omega)
      subst x
      have chunk : (raw.val.drop lo.val).take (i.val-lo.val) = cur := by
        rw [suffix,show i.val-lo.val = cur.length by omega,List.take_left]
      obtain ⟨⟨flow,v,call,view,only⟩,kept⟩ := law.split s lo i j valid (by omega) rfl (.inr here)
      rw [chunk,decide_eq_false (Nat.ne_of_lt lt)] at only kept
      rw [List.splitOn_append_cons_self_of_not_mem clean]
      have nonempty : (xs.splitOn sep).isEmpty = false := by simp
      have step := (only _).mpr rfl
      cases view with
      | failed =>
        refine ⟨_,_,iterate_done call,rfl,fun r => ⟨?_,fun e =>
          e.symm ▸ .fail (by rw [nonempty];exact step)⟩⟩
        intro h;cases h with
        | fail => rfl
        | next more _ => rw [nonempty] at more;cases (only _).mp more
      | @added t =>
        have tail : raw.val.drop j.val = xs := by
          change raw.val.drop (i.val+1) = xs
          rw [← List.drop_drop,head];rfl
        obtain ⟨_,out,done,rfl,spec⟩ := ih [] t j j n tail lt rfl (by simp) (kept _ step) (by omega)
        refine ⟨_,_,(iterate_step call).trans done,rfl,fun r => ⟨?_,fun e =>
          .next (by rw [nonempty];exact step) ((spec _).mpr e)⟩⟩
        intro h;cases h with
        | fail bad => rw [nonempty] at bad;cases (only _).mp bad
        | next more rest =>
          rw [nonempty] at more
          cases (only _).mp more
          exact (spec _).mp rest

#print axioms SplitLaw.exact
end AuthzProof.Transcoding
