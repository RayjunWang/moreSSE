import Paper.IntegerSign

/-! # The integer sign and the sign on the Perron row -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Clearing
open Williams.PositiveDelay Williams.Components Matrix
variable {I J P : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
  {A : Matrix I I ℕ} {B : Matrix J J ℕ} {U : Matrix I J ℕ} {V : Matrix J I ℕ}
  {C : Matrix I I ℤ} {D : Matrix J J ℤ} {Z : Matrix I J ℤ} {Y : Matrix J I ℤ}
  {q k n m a b d : ℕ}

open Oscillation

variable {t u : ℝ} {x : I → ℝ} {y : J → ℝ}

theorem cast_power (C : Matrix I I ℤ) (n : ℕ) :
    Oscillation.cast (C^n) = Oscillation.cast C^n :=
  map_pow ((Int.castRingHom ℝ).mapMatrix) C n

omit [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J] in
theorem positive (l : Bright Z) (i : I) (j : J) : 0 < Oscillation.cast Z i j := by
  change (0:ℝ) < (Z i j:ℝ)
  exact_mod_cast l i j

theorem baseRow [Nonempty I] (p : Bright C) :
    ∃ t x, Weight (Oscillation.cast C) x t := by
  have g : Good C := fun i j => (p i j).le
  have h : ∀ i j, 0 < (natural C ^ 1) i j := by
    intro i j
    rw [pow_one]
    change 0 < (C i j).toNat
    have := p i j
    omega
  obtain ⟨r,w,_,_,u⟩ := normal (by decide : (0:ℕ)<1) h
  rw [← ints_nat g,cast_ints]
  exact ⟨r,w,u.weight⟩

omit [Fintype J] [DecidableEq J] in
theorem moved [Nonempty I] (u₀ : Weight (Oscillation.cast C) x t)
    (l : Plus C Z) (j : J) : 0 < (x ᵥ* Oscillation.cast Z) j := by
  obtain ⟨m,hm⟩ := l
  have d : 0 < (x ᵥ* Oscillation.cast (C^m * Z)) j :=
    Finset.sum_pos (fun i _ => mul_pos (u₀.pos i) (positive hm i j)) Finset.univ_nonempty
  rw [cast_mul,cast_power,← vecMul_vecMul,power_left u₀.mul,smul_vecMul,
    Pi.smul_apply,smul_eq_mul] at d
  exact pos_of_mul_pos_right d (pow_nonneg (zero_le_one.trans u₀.rate) _)

theorem plus_iff [Nonempty I] [Nonempty J] (p : Bright C) (l : Bright D)
    (v : Signed C D Z Y k) (u₀ : Weight (Oscillation.cast C) x t) (hy : ∀ j, 0 < y j)
    (eq : x ᵥ* Oscillation.cast Z = u • y) : Plus C Z ↔ 0 < u := by
  obtain ⟨j⟩ := ‹Nonempty J›
  constructor
  · intro a
    have h := moved u₀ a j
    rw [eq,Pi.smul_apply,smul_eq_mul] at h
    exact pos_of_mul_pos_left h (hy j).le
  · intro a
    rcases signs p l v.forward v.first v.second with h|h
    · exact h
    have z : Oscillation.cast (-Z) = -Oscillation.cast Z := by
      ext i j
      simp [Oscillation.cast]
    have m := moved u₀ h j
    rw [z,vecMul_neg,eq,Pi.neg_apply,Pi.smul_apply,smul_eq_mul] at m
    exact False.elim (not_lt.mpr (neg_nonpos.mpr (mul_pos a (hy j)).le) m)

end WilliamsSSE.Paper.Clearing
end
