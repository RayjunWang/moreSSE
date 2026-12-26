import Paper.ForbiddenInteger

/-! # From polynomial coefficient tests to graph data -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Forbidden
open Williams Williams.Rounding Williams.Crossing
variable {k m n j : ℕ} {a h x y : ℝ}
open Polynomial
local notation "S" => Rounding.S
local notation "P" => Polynomial ℝ
variable {p q u : Polynomial ℝ} {f g : Rounding.S}

theorem good (g : Whole p) (h : 0 < n) (u : Deep n (p:S))
    (v : ∀ j, n ≤ j → 0 ≤ p.coeff j) : Hub.Good (p:S) := by
  refine ⟨g,u.mono h,?_⟩
  intro j
  rcases lt_or_ge j n with l|l
  · rw [u j l]
  · rw [Polynomial.coeff_coe]
    exact v _ l

theorem delay (a : ℝ) (n : ℕ) : Deep n ((C a * z^n : P):S) := by
  rw [mul_comm]
  exact shifted _ _

theorem positive_delay (h : 0 < n) (e : 0 ≤ x) (u : Whole (C x * z^n)) :
    Hub.Good ((C x * z^n : P):S) := by
  apply good u h (delay _ _)
  intro j _
  rw [z_pow,← mul_assoc,← map_mul,coeff_C_mul_X_pow]
  split <;> positivity

theorem positive_z : Hub.Good (z:S) := by
  have h : z = C 1*z^1 := by simp
  rw [h]
  exact positive_delay (by decide) zero_le_one (by simpa only [map_one,one_mul,pow_one] using Whole.hub)

theorem trunc (n : ℕ) (u : Deep n (p:S)) (h : Ends n q) :
    ∀ j, q.coeff j = if j < n then (q+p).coeff j else 0 := by
  intro j
  split
  next hj =>
    have v := u j hj
    rw [coeff_coe] at v
    rw [coeff_add,v,add_zero]
  next hj => exact h j (le_of_not_gt hj)

end WilliamsSSE.Paper.Forbidden
end
