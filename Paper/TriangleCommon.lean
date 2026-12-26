import Paper.TriangleBilinear

/-! # The bracket on the spare-index factors -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.TriangleSymbol
open Williams Williams.Restriction Williams.Restriction.Stable
open Williams.Restriction.Truncation Williams.Layer
open WilliamsSSE.Paper.Symbols (ds)
variable {R : Type} [CommRing R] {i j k l : ℕ} {a b c f r s t x y : R}
variable {u v w : Rˣ}

theorem projected {x y : St R} (e : project x=project y) (z : St R) :
    bracket x z=bracket y z := by
  have a : project (x*y⁻¹)=1 := by rw [map_mul,map_inv,e,mul_inv_cancel]
  have h (u v : St R) (w : ∀ z, Commute u z) : bracket (u*v) z=bracket v z := by
    rw [(w v).eq]
    unfold bracket
    rw [assoc v u z,(w z).eq,← assoc v z u,← assoc z v u,mul_inv_rev,← assoc,mul_inv_cancel_right]
  simpa using h (x*y⁻¹) y (kernel_central a)

theorem reverse (ij : i ≠ j) (u : Rˣ) :
    project (tor i j u) = project (tor j i u⁻¹) := by
  ext v k
  rw [tor,tor,diagonal_apply ij (vr u),diagonal_apply ij.symm (vr u⁻¹),inv_inv]
  by_cases e : k=i
  · subst k;simp [weight,ij]
  simp [weight,e]

theorem common_last (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) (u v : Rˣ) :
    bracket (tor i k u) (tor j k v) = brace u v := by
  rw [projected (reverse ik u),bracket_swap,projected (reverse jk v),← bracket_swap,
    common_first ik.symm jk.symm ij,left_inv,right_inv,inv_inv]

theorem swap_last (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) (u v : Rˣ) :
    tor i k u * tor j k v = brace u v * (tor j k v * tor i k u) := by
  rw [← common_last ij ik jk,← bracket_mul]

end WilliamsSSE.Paper.TriangleSymbol
end
