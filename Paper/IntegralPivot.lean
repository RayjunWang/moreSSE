import Paper.IntegralColumns

/-! # A pivot of absolute value one by Euclidean division -/
set_option autoImplicit false
namespace WilliamsSSE.Paper.IntegralReduction
open Matrix Williams Williams.Depth

variable {I : Type} [Fintype I] [DecidableEq I]
  {A B : Matrix I I ℤ} {S : Finset I} {a i j : I}

/-- A least positive absolute value among columns obtained by elementary
row additions divides each coefficient of that column on the unfinished set. -/
theorem least (ha : a ∈ S) (h : Step S A B) (hi : i ∈ S) (ne : B i a ≠ 0)
    (low : ∀ (C : Matrix I I ℤ) (k : I), Step S A C → k ∈ S → C k a ≠ 0 →
      (B i a).natAbs ≤ (C k a).natAbs) :
    B i a ∣ 1 := by
  apply h.primitive ha
  intro j hj
  by_cases e : j = i
  · subst j
    exact dvd_refl _
  rw [Int.dvd_iff_emod_eq_zero]
  by_contra q
  let C := transvection j i (-(B j a / B i a)) * B
  have r : C j a = B j a % B i a := by
    unfold C
    rw [transvection_mul_apply_same, Int.emod_def, neg_mul, mul_comm (B j a / B i a)]
    rfl
  have c := low C j (h.add e hi _) hj (by rwa [r])
  rw [r] at c
  have u := Int.emod_lt (B j a) ne
  have z := Int.emod_nonneg (B j a) ne
  omega

theorem unit_entry (ha : a ∈ S) (h : Step S A A) :
    ∃ B i, Step S A B ∧ i ∈ S ∧ B i a * B i a = 1 := by
  classical
  let P (n : ℕ) := ∃ (C : Matrix I I ℤ) (j : I),
    Step S A C ∧ j ∈ S ∧ C j a ≠ 0 ∧ (C j a).natAbs = n
  obtain ⟨k, hk, x⟩ := h.nonzero ha
  have has : ∃ n, P n := ⟨_, A, k, h, hk, x, rfl⟩
  obtain ⟨B, i, g, hi, ne, v⟩ := Nat.find_spec has
  have d := least ha g hi ne (by
    intro C j f hj q
    rw [v]
    exact Nat.find_min' has ⟨C, j, f, hj, q, rfl⟩)
  have b := Nat.eq_one_of_dvd_one (Int.natAbs_dvd_natAbs.mpr d)
  refine ⟨B, i, g, hi, ?_⟩
  rcases (show B i a = 1 ∨ B i a = -1 by omega) with k | k <;> rw [k] <;> decide

theorem Step.place (h : Step S A B) (hi : i ∈ S) (ne : j ≠ i) (sq : B i a * B i a = 1) :
    ∃ C, Step S A C ∧ C j a = 1 := by
  refine ⟨_, h.add ne hi ((1-B j a)*B i a), ?_⟩
  rw [transvection_mul_apply_same, mul_assoc, sq, mul_one]
  omega

/-- When there is only one unfinished column its diagonal entry already
equals the determinant. This avoids choosing an auxiliary row in size one. -/
theorem Step.last (h : Step S A B) (only : ∀ i ∈ S, i = a) : B a a = 1 := by
  have e : (1 : Matrix I I ℤ).updateCol a (fun i => B i a) = B := by
    ext i j
    by_cases m : j = a
    · subst j
      rw [updateCol_self]
    · rw [updateCol_ne m, h.fixed j (fun v => m (only j v)) i]
  have u := congrArg Matrix.det e
  rw [← cramer_apply, cramer_one, h.det] at u
  exact u

theorem diagonal_entry (ha : a ∈ S) (h : Step S A A) :
    ∃ B, Step S A B ∧ B a a = 1 := by
  by_cases single : ∀ i ∈ S, i = a
  · exact ⟨A, h, h.last single⟩
  push Not at single
  obtain ⟨j, hj, ne⟩ := single
  obtain ⟨B, i, t, hi, sq⟩ := unit_entry ha h
  by_cases e : a = i
  · subst i
    obtain ⟨C, u, z⟩ := t.place hi ne sq
    exact u.place hj (Ne.symm ne) (a := a) (by rw [z, one_mul])
  exact t.place hi e sq

end WilliamsSSE.Paper.IntegralReduction
