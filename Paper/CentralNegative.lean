import Paper.CentralProfile
import Paper.CentralField7
import Mathlib.Tactic.FieldSimp

/-! # The negative roots of the septic -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Central
open Polynomial
variable {n d : ℕ} {g : Fin n → ℤ} {R : Type} [CommRing R] {z : R}
variable {x y : ℝ}

namespace Model7

theorem negative_normal (p : 0 < x) (r : Relation g7 (-x)) :
    x^6 + 23*x^3 - 28*x^2 + 33*x=17+x⁻¹ := by
  field_simp
  linear_combination -(relation _).mp r

theorem cubic (p : 0 < x) (e : x < y) :
    23*x^3 - 28*x^2 + 33*x < 23*y^3 - 28*y^2 + 33*y := by
  have h : 0 < 23*(x^2+x*y+y^2)-28*(x+y)+33 := by
    nlinarith only [sq_nonneg (23*x-14),sq_nonneg (23*y-14),mul_pos p (p.trans e)]
  linarith only [show 0 < (y-x)*(23*(x^2+x*y+y^2)-28*(x+y)+33) from
    mul_pos (sub_pos.mpr e) h]

theorem negative_le (a : Relation g7 x) (b : Relation g7 y) (t : y < 0) : y ≤ x := by
  by_contra! h
  have p := neg_pos.mpr t
  have e := neg_lt_neg h
  have r := negative_normal p (by rwa [neg_neg] : Relation g7 (- -y))
  have s := negative_normal (p.trans e) (by rwa [neg_neg] : Relation g7 (- -x))
  linarith only [r,s,cubic p e,pow_le_pow_left₀ p.le e.le 6,
    (inv_le_inv₀ (p.trans e) p).mpr e.le]

end Model7

end WilliamsSSE.Paper.Central
end

