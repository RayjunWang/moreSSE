import Paper.CentralProfile
import Paper.CentralField5
import Mathlib.Tactic.FieldSimp

/-! # Only one possible real place of the quintic -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Central
open Polynomial
variable {n d : ℕ} {g : Fin n → ℤ} {R : Type} [CommRing R] {z : R}
variable {x y : ℝ}

namespace Model5

theorem root_pos (r : Relation g5 x) : 0 < x := by
  by_contra! h
  have t := mul_nonpos_of_nonneg_of_nonpos (pow_nonneg (sq_nonneg x) 2) h
  nlinarith only [t,(relation x).mp r,sq_nonneg x,sq_nonneg (x^2)]

theorem normalized (r : Relation g5 x) : x=1+3*(x⁻¹)^2+(x⁻¹)^4 := by
  have p := (root_pos r).ne'
  field_simp
  linear_combination (relation x).mp r

theorem ordered (a : Relation g5 x) (b : Relation g5 y) : y ≤ x := by
  by_contra! h
  have p := root_pos a
  have q := root_pos b
  have t := (inv_le_inv₀ q p).mpr h.le
  linarith only [normalized a,normalized b,h,
    pow_le_pow_left₀ (inv_nonneg.mpr q.le) t 2,pow_le_pow_left₀ (inv_nonneg.mpr q.le) t 4]

theorem rank_bound : Profile g5 2 := by
  apply profile (m := 1) (by decide) (by exact ⟨2,rfl⟩) (by decide) irreducible
  exact ⟨fun _ => 0,fun _ _ a b _ => le_antisymm (ordered b a) (ordered a b)⟩

end Model5

end WilliamsSSE.Paper.Central
end

