import Paper.ForbiddenWord

/-! # Comparison with the exact return series -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Forbidden
open Williams Williams.Rounding Williams.Crossing
variable {k m n j : ℕ} {a h y : ℝ}
open Polynomial
local notation "S" => Rounding.S
local notation "P" => Polynomial ℝ
variable {p q u : Polynomial ℝ} {f g : Rounding.S}
open Matrix
local notation "I" => Fin 3
local notation "M" => Matrix I I S
local notation "PM" => Matrix I I P
local notation "G" => (Matrix I I S)ˣ
local notation "W" => I → S
local notation "V" => I → ℝ
local notation "N" => (2*k)

open Side

def Mx (s : Side k) (w : S) : M := schur w s.D s.L (O k)
def returns (s : Side k) (w : S) : M := 1 - Mx s w

theorem low_terms (s : Side k) (w : S) :
    Vanish (4*N) (returns s w - castSeries (Matrix.of s.Q)) := by
  have h : returns s w - castSeries (Matrix.of s.Q) = w • vecMulVec s.L (O k) := by
    unfold returns Mx schur Side.D
    abel
  rw [h]
  intro i j
  simp only [Matrix.smul_apply,smul_eq_mul,vecMulVec_apply]
  rw [mul_comm w,show 4*N=3*N+N by omega]
  exact ((delay (s.x i) (3*N)).mul (delay β N)).mul_right _

theorem cut (s : Side k) (w : S) (i j : I) (m : ℕ) :
    (s.Q i j).coeff m =
      if m < 4*N then PowerSeries.coeff m (returns s w i j) else 0 := by
  split
  next h =>
    have e := low_terms s w i j m h
    rw [Matrix.sub_apply,cast_apply,Matrix.of_apply,map_sub,coeff_coe,sub_eq_zero] at e
    exact e.symm
  next h => exact s.stop_Q i j m (le_of_not_gt h)

theorem jet (s : Side k) (w : S) : Vanish N (Mx s w - 1) := by
  have l : Vanish N (castSeries (Matrix.of s.Q)) := fun i j => s.late i j
  have h := ((low_terms s w).mono (by omega : N ≤ 4*N)).add l
  rw [sub_add_cancel,returns] at h
  exact h.flip

theorem flat (g : Data k) : Vanish N ((word k).val - 1) := by
  rw [finish,← map_one castSeries,← map_sub]
  exact fun i j => (target g).low i j

theorem impossible (g : Data k) (w : S) :
    PowerSeries.coeff k ((1 - ((below k).value⁻¹).val * Mx (source g) w) 1 0) = -1 := by
  have hk := g.pos
  rw [first_step]
  let V₀ := down (PowerSeries.X^k:S)
  have h := (jet (source g) w).left V₀ 1 0 k (by omega)
  rw [Matrix.mul_sub,mul_one,Matrix.sub_apply,map_sub,sub_eq_zero] at h
  rw [Matrix.sub_apply,map_sub,h,Matrix.one_apply_ne (by decide),map_zero]
  simp [V₀,down,Matrix.transvection,PowerSeries.coeff_X_pow]

end WilliamsSSE.Paper.Forbidden
end
