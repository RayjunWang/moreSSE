import Paper.ForbiddenNull

/-! # The three positive coordinates of the null row -/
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

def cov (u : ℝ) : V := ![1-u^2+u^3,1+u^2+u^4-u^3,1]

theorem backward (u : ℝ) : cov u ᵥ* mat u = ones := by
  funext j
  fin_cases j <;> simp [cov,mat,vecMul,dotProduct,Fin.sum_univ_three,ones] <;> ring

theorem evaluate (k : ℕ) (h : ℝ) :
    Spec h (castSeries (U k)) = mat (h^k) := by
  rw [polynomial_U]
  apply Matrix.ext
  intro i j
  rw [spec_apply,cast_apply,ev_poly]
  fin_cases i <;> fin_cases j <;> simp [mat]

theorem AtRoot.pos_cov (e : AtRoot k h) (g : Data k) (i : I) :
    0 < cov (h^k) i := by
  have hp := pow_pos e.pos k
  have hl := pow_lt_one₀ e.pos.le (e.le.trans rlt) g.pos.ne'
  have m := pow_lt_one₀ hp.le hl (show (2:ℕ) ≠ 0 by decide)
  have n := pow_lt_one₀ hp.le hl (show (3:ℕ) ≠ 0 by decide)
  fin_cases i <;> simp [cov] <;> linarith [pow_pos hp 3, pow_pos hp 4,sq_nonneg (h^k)]

theorem positive_pair {p q : V} (a : ∀ i, 0 < p i) (c : ∀ i, 0 < q i) :
    0 < p ⬝ᵥ q :=
  Finset.sum_pos (fun j _ => mul_pos (a j) (c j)) Finset.univ_nonempty

end WilliamsSSE.Paper.Forbidden
end
