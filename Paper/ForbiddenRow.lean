import Paper.ForbiddenBase

/-! # Leading column ratios and the delayed integer coefficients -/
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

theorem row_bounds (g : Data k) (i : I) :
    1/2 ≤ rowValue k i ∧ rowValue k i ≤ 2 := by
  have h := g.large
  have low (m : ℕ) : 0 ≤ r^m := pow_nonneg rp.le _
  have high (m : ℕ) (e : 2 ≤ m) : r^m ≤ 1/4 :=
    (pow_le_pow_of_le_one rp.le rlt.le e).trans (by norm_num [r])
  have a := high (2*k) (by omega)
  have b := high (3*k) (by omega)
  have c := high (4*k) (by omega)
  fin_cases i <;> norm_num [rowValue] <;>
    constructor <;> linarith [low (2*k),low (3*k),low (4*k)]

def Cleared (k : ℕ) (t : ℝ) := Whole (C (β*t) * z^(3*(2*k)))

theorem Cleared.add (e : Cleared k h) (l : Cleared k a) : Cleared k (h+a) := by
  rw [Cleared,mul_add,map_add,add_mul]
  exact Whole.add e l

theorem Cleared.sub (e : Cleared k h) (l : Cleared k a) : Cleared k (h-a) := by
  rw [Cleared,mul_sub,map_sub,sub_mul]
  exact Whole.sub e l

theorem Cleared.powers (g : Data k) (e : n ≤ 4*k) : Cleared k (r^n) := by
  have hk := g.large
  rw [Cleared,β,← pow_add]
  exact Whole.delayed (by omega)

theorem row_integer (g : Data k) (i : I) : Cleared k (rowValue k i) := by
  have h : Cleared k 1 := by simpa only [pow_zero] using Cleared.powers g (Nat.zero_le (4*k))
  have u := Cleared.powers g (show 2*k ≤ 4*k by omega)
  have v := Cleared.powers g (show 3*k ≤ 4*k by omega)
  have w := Cleared.powers g (show 4*k ≤ 4*k by omega)
  fin_cases i
  · exact ((h.add u).add w).add v
  · exact (h.sub u).sub v
  · exact h

end WilliamsSSE.Paper.Forbidden
end
