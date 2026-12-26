import Paper.StableBasis

/-! # Coordinate norm on the ambient algebra and the regular trace equations -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.StableOrder
open WilliamsSSE.Lattice WilliamsSSE.Order Module
variable {E F : Type} [Ring E] [Algebra ℚ E] [Ring F] [Algebra ℚ F]
  {Λ : Subring E} {Ω : Subring F} {π : E →ₐ[ℚ] F} {I : Ideal E}
  {s m r b n h u H v B i j ℓ : ℕ} {o : Basis (Fin s) ℚ E} {o' : Basis (Fin n) ℚ F}
  {a : Gauge E} {g : Gauge F} {D : Fin s → Dual ℚ F} {x y : E}

theorem coord_norm (o : Basis (Fin s) ℚ E) : ∃ a : Gauge E, Peak a o.coord := by
  apply peak
  intro x e
  exact o.repr.injective (Finsupp.ext fun i => by rw [map_zero];exact e i)

theorem coord_small (p : Peak a o.coord) (z : Forms.Integral Λ.toAddSubgroup o) :
    SmallBasis Λ.toAddSubgroup a (↑(1:ℕ):ℚ) o := by
  refine ⟨z.1,fun i => p.le (by positivity) (fun j => ?_)⟩
  change |o.repr (o i) j| ≤ _
  rw [Basis.repr_self,Finsupp.single_apply]
  split <;> norm_num

theorem trace_bound (p : Peak a o.coord) (z : Forms.ProductBound o r) (i : Fin s) (x : E) :
    |regular E (x*o i)| ≤ ((s*Forms.trCap s r:ℕ):ℚ)*a x := by
  have w : regular E (x*o i) = ∑ k, o.repr x k * regular E (o k*o i) := by
    conv => lhs;rw [← o.sum_repr x]
    simp only [Finset.sum_mul,smul_mul_assoc,map_sum,map_smul,smul_eq_mul]
  rw [w]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ _ : Fin s, (Forms.trCap s r:ℚ)*a x := by
      refine Finset.sum_le_sum fun k _ => ?_
      rw [abs_mul,mul_comm]
      exact mul_le_mul (Forms.trace_cap z k i) (p.bound x k) (abs_nonneg _) (by positivity)
    _ = _ := by simp [mul_assoc]

end WilliamsSSE.Paper.StableOrder
end
