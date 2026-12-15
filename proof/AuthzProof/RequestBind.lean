module
public import AuthzProof.Guards

/-! Gateway HTTP/JSON transcoding and request binding laws (§§4.2, 4.4).
    Proves method mismatch and physical byte-limit refusal on `Gateway.route`,
    and exercises direct kernel reductions (`rfl` and `#reduce`) on
    `Gateway.parse`, `Gateway.route`, and `Gateway.normalize` (matching
    path+query+header, conflicting field refusal, and malformed template refusal). -/

@[expose] public section
open Aeneas.Bounded authz
namespace AuthzProof.RequestBind

theorem gateway_route_wrong_method (g : request.Gateway) (m target : name.Text)
    (hne : g.method ≠ m) :
    request.Gateway.route g m target = .ok none := by
  unfold request.Gateway.route
  simp only [core.cmp.PartialEq.ne.trait_default, textEquality g.method m, bind_ok,
    decide_eq_false hne, Bool.not_false]
  rfl

theorem gateway_route_oversized (g : request.Gateway) (target : name.Text)
    (over : 4194304 < target.val.length) :
    request.Gateway.route g g.method target = .ok none := by
  unfold request.Gateway.route
  have hnil : target.val ≠ [] := by intro h; rw [h] at over; simp at over
  have hemp : core.slice.Slice.is_empty target = .ok false := by
    unfold core.slice.Slice.is_empty
    simp [hnil]
  have hgt : Slice.len target > (⟨4194304, by decide⟩ : Std.Usize) := over
  simp only [core.cmp.PartialEq.ne.trait_default, textEquality g.method g.method, bind_ok,
    decide_true, Bool.not_true, textAsBytes, hemp]
  dsimp only [Pure.pure, Bind.bind, Aeneas.Bounded.bind]
  rw [Slice.index_usize_of_lt target ⟨0, by decide⟩ (by dsimp; omega)]
  simp only [ite_eq_left hgt, ite_self]

section Closed

set_option maxRecDepth 8192

private def txt (xs : List Nat) (h : ∀ x ∈ xs, x < 256 := by decide)
    (len : xs.length < UScalarTy.Usize.size := by decide) : name.Text :=
  ⟨xs.attach.map fun ⟨x, hx⟩ => ⟨x, h x hx⟩, by simpa using len⟩

private def getMethod : name.Text := txt [71, 69, 84] -- "GET"
private def rpcName : name.Text := txt [119, 46, 71, 101, 116] -- "w.Get"
-- "/v1/{name=widgets/*}"
private def tmpl : name.Text :=
  txt [47, 118, 49, 47, 123, 110, 97, 109, 101, 61, 119, 105, 100, 103, 101, 116, 115, 47, 42, 125]

private theorem gateway_parse_malformed_reduce :
    -- Relative path "v1" rejected
    request.Gateway.parse getMethod rpcName (txt [118, 49]) = .ok none ∧
    -- Unclosed "{a" rejected
    request.Gateway.parse getMethod rpcName (txt [47, 123, 97]) = .ok none :=
  ⟨rfl, rfl⟩

private def routeCheck (target : name.Text) : Result (Option Bool) := do
  match ← request.Gateway.parse getMethod rpcName tmpl with
  | none => Result.ok none
  | some g =>
    let r ← request.Gateway.normalize g getMethod target ⟨[], by decide⟩ ⟨[], by decide⟩
    Result.ok (some r.ok)

private theorem gateway_normalize_reduce :
    -- "/v1/widgets/w1?name=widgets/w1" agrees -> ok = true
    routeCheck (txt [47, 118, 49, 47, 119, 105, 100, 103, 101, 116, 115, 47, 119, 49, 63,
                     110, 97, 109, 101, 61, 119, 105, 100, 103, 101, 116, 115, 47, 119, 49]) =
      .ok (some true) ∧
    -- "/v1/widgets/w1?name=widgets/w2" conflicts -> ok = false
    routeCheck (txt [47, 118, 49, 47, 119, 105, 100, 103, 101, 116, 115, 47, 119, 49, 63,
                     110, 97, 109, 101, 61, 119, 105, 100, 103, 101, 116, 115, 47, 119, 50]) =
      .ok (some false) :=
  ⟨rfl, rfl⟩

#reduce routeCheck (txt [47, 118, 49, 47, 119, 105, 100, 103, 101, 116, 115, 47, 119, 49, 63,
                         110, 97, 109, 101, 61, 119, 105, 100, 103, 101, 116, 115, 47, 119, 49])
#reduce routeCheck (txt [47, 118, 49, 47, 119, 105, 100, 103, 101, 116, 115, 47, 119, 49, 63,
                         110, 97, 109, 101, 61, 119, 105, 100, 103, 101, 116, 115, 47, 119, 50])

end Closed

#print axioms gateway_route_wrong_method
#print axioms gateway_route_oversized
#print axioms gateway_parse_malformed_reduce
#print axioms gateway_normalize_reduce

end AuthzProof.RequestBind
