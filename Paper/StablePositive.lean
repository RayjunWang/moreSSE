import Paper.StableInitial

/-! # The supplied nonnegative lag gives a positive rational reference -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.StableOrder
open Module WilliamsSSE.Order
variable {E F : Type} [Ring E] [Ring F] {Λ : Subring E}
  {P Q t u x y : E} {m n k j q : ℕ}
open WilliamsSSE.Filtered Williams.PositiveDelay
variable [Algebra ℚ E] {J : Type} [Fintype J] [DecidableEq J]
  {R : Subring (Matrix J J ℤ)} {T U X : R} {C : Matrix J J ℕ}
  {ι : E →ₐ[ℚ] Matrix J J ℚ} {i : R →+* E}

variable {V Y : R}

theorem positive_read {ψ : E →ₗ[ℚ] Matrix J J ℚ} (t : up T.val=Corner.timeOf C^q)
    (u : Corner.Reads ψ T n x X) (h : Good X.val) : Corner.Eventually C ψ x := by
  refine ⟨q*n,fun i j => ?_⟩
  rw [pow_mul,← t,← u,up_apply]
  exact_mod_cast h i j

theorem Projection.positive (p : Projection (i T) P (n+1))
    (compat : ∀ x, ι (i x)=up x.val) (v : up T.val=Corner.timeOf C^q)
    (a : Cross T U V X Y k) (h : Good T.val) (b : Good X.val) (d : Good Y.val) :
    ∃ u : Corner.Pair (adjoin i.range p) (clock (i T) P) (P*i U) (P*i V),
      Corner.Eventually C (watch ι P) u.forward ∧ Corner.Eventually C (watch ι P) u.back ∧
      Corner.Reads (watch ι P) T (n+1) u.forward (T^(n+1)*X) := by
  obtain ⟨u,r,s⟩ := p.start compat v a
  refine ⟨u,positive_read v r ?_,positive_read v s ?_,r⟩
  · rw [Subring.coe_mul,Subring.coe_pow]
    exact (h.pow _).mul b
  rw [Subring.coe_mul,Subring.coe_pow]
  exact (h.pow _).mul d

end WilliamsSSE.Paper.StableOrder
end
