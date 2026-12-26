import Paper.LongLevels

/-! # Removing the second vertex and the three loops for path counting -/
set_option autoImplicit false
section
namespace WilliamsSSE.Paper.Words.Long
open Williams Williams.Components Williams.PositiveDelay Matrix Finset
open scoped Classical
variable {a h k t l : ℕ}


def avoiding (t a h : ℕ) : Matrix (V t) (V t) ℕ := Matrix.of fun i j =>
  if i = j ∨ i = y ∨ j = y then 0 else G t a h i j

theorem climb_steps (i j : V t) (p : (avoiding t a h ^ k) i j ≠ 0) :
    height i + k ≤ height j := by
  induction k generalizing i with
  | zero =>
    by_cases w : i = j
    · simp [w]
    simp [pow_zero,w] at p
  | succ k ih =>
    rw [pow_succ',Matrix.mul_apply] at p
    obtain ⟨b,_,q⟩ := exists_ne_zero_of_sum_ne_zero p
    obtain ⟨e,d⟩ := mul_ne_zero_iff.mp q
    change (if i = b ∨ i = y ∨ b = y then 0 else G t a h i b) ≠ 0 at e
    split at e
    · contradiction
    have w := (climbs i b e).resolve_right (by rintro ⟨rfl,_⟩; simp_all)
    have v := ih b d
    omega

theorem no_long_path (i j : V t) (w : t+2 < k) :
    (avoiding t a h ^ k) i j = 0 := by
  by_contra b
  have p := (climb_steps i j b).trans (height_bound j)
  omega

end WilliamsSSE.Paper.Words.Long
end
