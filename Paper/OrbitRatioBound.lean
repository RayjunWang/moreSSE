import Paper.OrbitPolynomialBound
import Paper.OrbitDeterminant

/-! # Uniform two-sided estimates for determinants and their quotients -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Orbit
open Matrix Polynomial
variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq J]
  {x : I → ℂ} {z : ℂ} {m h d : ℕ}

def polyCost (e m k d h : ℕ) := k.factorial * (e * (h * radius e m ^ d)) ^ k

theorem Rep.polynomial_matrix (a : Rep x z m) (F : Matrix J J ℤ[X])
    (b : ∀ i j, Coefficients (F i j) d h) :
    Rep x (F.map (aeval z)).det (polyCost (Fintype.card I) m (Fintype.card J) d h) := by
  apply Rep.det
  exact fun i j => a.polynomial _ (b i j)

theorem Rep.ratio_bounds {r s : ℂ} (a : Rep x r m) (b : Rep x s m)
    (e : x ≠ 0) (u : r ≠ 0) (v : s ≠ 0) :
    1 ≤ size (Fintype.card I) m * ‖r/s‖ ∧ ‖r/s‖ ≤ size (Fintype.card I) m := by
  refine ⟨ratio_low b a e (div_ne_zero u v),b.quotient ?_ v e⟩
  rw [mul_div_cancel₀ _ v]
  exact a

theorem ratio_test (a : Rep x z m) (e : x ≠ 0) (F G : Matrix J J ℤ[X])
    (b : ∀ i j, Coefficients (F i j) d h)
    (c : ∀ i j, Coefficients (G i j) d h)
    (u : (F.map (aeval z)).det ≠ 0) (v : (G.map (aeval z)).det ≠ 0) :
    let w := (F.map (aeval z)).det / (G.map (aeval z)).det
    let K := size (Fintype.card I) (polyCost (Fintype.card I) m (Fintype.card J) d h)
    1 ≤ (K:ℝ)*‖w‖ ∧ ‖w‖ ≤ K :=
  (a.polynomial_matrix F b).ratio_bounds (a.polynomial_matrix G c) e u v

end WilliamsSSE.Paper.Orbit
end
