import Paper.ConeMultiplier

/-!
# The Perron sign test on the ordered stationary modules
-/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Stationary
open Williams Williams.Components Williams.PositiveDelay Matrix Filter Topology
open WilliamsSSE.Signed (Mat)
open WilliamsSSE.Perron (realM realM_pow Both other)
variable {m n : ℕ} {A : Mat m m} {B : Mat n n} {r s : ℝ}
  {x y : Fin m → ℝ} {u v : Fin n → ℝ}

namespace PerronPair
variable {g : D A ≃ₗ[ℤ] D B}

theorem sign (a : PerronPair A r x y) (b : PerronPair B s u v)
    (e : StationaryIso g) : Ordered g ↔ 0 < multiplier x b g := by
  constructor
  · intro h
    obtain ⟨z,hz⟩ := a.has_positive
    have p := (h.2 z).mp ((a.cone_iff z).mpr (Or.inr hz))
    rw [b.cone_iff] at p
    rcases p with p|p
    · have w := g.injective (p.trans (map_zero g).symm)
      rw [w,map_zero] at hz
      exact (lt_irrefl _ hz).elim
    rw [a.eval_map b e] at p
    exact pos_of_mul_pos_left p hz.le
  intro h
  refine ⟨e,fun z => ?_⟩
  rw [a.cone_iff,b.cone_iff,a.eval_map b e,map_eq_zero_iff g g.injective,
    mul_pos_iff_of_pos_left h]

end PerronPair

/-- The two primitive inputs use the same positive eigenvalue. Evaluation on
the full direct limits differs by one nonzero scalar, whose sign decides
order preservation. No positive representative is assumed in advance. -/
theorem primitive_sign (a : PrimitiveGraph A) (b : PrimitiveGraph B)
    {g : D A ≃ₗ[ℤ] D B} (h : StationaryIso g) :
    ∃ (r : ℝ) (x y : Fin m → ℝ) (u v : Fin n → ℝ)
      (p : PerronPair A r x y) (q : PerronPair B r u v) (c : ℝ),
      c ≠ 0 ∧ (∀ z, q.functional (g z) = c * p.functional z) ∧
      (Ordered g ↔ 0 < c) := by
  obtain ⟨r,x,y,p⟩ := positive_pair a
  obtain ⟨s,u,v,q⟩ := positive_pair b
  have e := p.rate_eq q h
  subst s
  exact ⟨r,x,y,u,v,p,q,_,p.multiplier_ne_zero q h,p.eval_map q h,p.sign q h⟩

end WilliamsSSE.Paper.Stationary
end
