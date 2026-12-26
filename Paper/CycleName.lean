import Paper.MarkedCycle
import Paper.SwitchChart

/-! # Short direct loops in a calibrated graph -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Decoration
open Williams Williams.Rounding Williams.Crossing Matrix
open PowerSeries Rounding.Hub Phase Estimate Finset
open Subdivision Periods Orbits
variable {I J : Type} [Fintype I] [DecidableEq I] [DecidableEq J] [Fintype J]
variable {p : Matching I J} {n m k N j : ℕ} [NeZero j] {r R f : ℝ}
  {L : I → S} {d e : J → ℕ} {s : Estimate.Scale} {z w : S}
  {U V : HubMatrix I}
open scoped Fin.CommRing Fin.NatCast

omit [Fintype I] [NeZero j] in
theorem has_edge (v : Valid U) (i l : I) (t : 0 < j)
    (a : coeff j ((1-U) (some i) (some l)) = 1) :
    code U (j-1) (some i) (some l) ≠ 0 := by
  have b := code_cast v (j-1) (some i) (some l)
  rw [Nat.sub_add_cancel t,a] at b
  intro h
  rw [h] at b
  norm_num at b

omit [NeZero j] in
theorem at_mark {D : Matrix I I S} {P Q : I → S}
    (a : Phase.Ready s r R f k z w L D P Q) (t : j < k) {i : I} (h : L i = X^j) :
    coeff j ((1-hub z D P Q) (some i) (some i)) = 1 := by
  have u := a.jet i i j t
  rw [Matrix.sub_apply,map_sub,sub_eq_zero,start,diagonal_apply,if_pos rfl,h] at u
  rw [Matrix.sub_apply,one_apply,if_pos rfl]
  change coeff j (1-D i i) = 1
  rw [map_sub,u,← map_sub,sub_sub_cancel,coeff_X_pow,if_pos rfl]

theorem mark_visit {D : Matrix I I S} {P Q : I → S}
    (a : Phase.Ready s r R f k z w L D P Q)
    (b : Expansion (code (hub z D P Q))) (α : Fin m ≃ Option I ⊕ b.R)
    (t : j < k) {i : I} (h : L i = X^j) :
    ∃ x : Exact j (number b.graph α), site α x.val 0 = .inl (some i) ∧
      ∀ l, l ≠ 0 → ∃ y, site α x.val l = .inr y :=
  loop_visit b α (has_edge a.graph i i (NeZero.pos j) (at_mark a t h))

omit [Fintype I] [Fintype J] [DecidableEq J] in
theorem split_visit (v : Valid U) (a : SplitEdges N p d e U)
    (b : Expansion (code U)) (α : Fin m ≃ Option I ⊕ b.R)
    (i : J) (t : j ≤ N) (eq : d i+e i = j) (l : 0 < d i) (r : 0 < e i) :
    ∃ x : Exact j (number b.graph α), site α x.val 0 = .inl (some (p.src i)) ∧
      site α x.val (d i : Fin j) = .inl (some (p.aux i)) := by
  have ⟨h₁,h₂⟩ := a i (eq.trans_le t)
  exact around_two b α l r eq (fun h => p.apart i i (Option.some.inj h))
    (has_edge v _ _ l h₁) (has_edge v _ _ r h₂)

end WilliamsSSE.Paper.Decoration
end
