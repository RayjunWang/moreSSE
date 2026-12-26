import Paper.IntegralPivot

/-! # Clearing a column and completing integer elimination -/
set_option autoImplicit false
namespace WilliamsSSE.Paper.IntegralReduction
open Matrix Williams Williams.Depth

variable {I : Type} [Fintype I] [DecidableEq I]
  {A B : Matrix I I ℤ} {S : Finset I} {a i j : I}

theorem Step.clear (h : Step S A B) (ha : a ∈ S) (e : B a a = 1)
    (rows : Finset I) :
    ∃ C, Step S A C ∧ C a a = 1 ∧ ∀ i ∈ rows, i ≠ a → C i a = 0 := by
  induction rows using Finset.induction_on with
  | empty => exact ⟨B, h, e, by simp⟩
  | @insert i rows _ ih =>
    obtain ⟨C, t, v, w⟩ := ih
    by_cases same : i = a
    · subst i
      refine ⟨C, t, v, ?_⟩
      intro j hj q
      exact w j ((Finset.mem_insert.mp hj).resolve_left q) q
    refine ⟨_, t.add same ha (-C i a), ?_, ?_⟩
    · rw [transvection_mul_apply_of_ne _ _ _ _ (Ne.symm same), v]
    · intro j hj ne
      by_cases u : j = i
      · subst j
        rw [transvection_mul_apply_same, v, mul_one, add_neg_cancel]
      rw [transvection_mul_apply_of_ne _ _ _ _ u]
      exact w j ((Finset.mem_insert.mp hj).resolve_left u) ne

theorem finish (h : Step (insert a S) A A) :
    ∃ C, Step S A C := by
  have ha' := Finset.mem_insert_self a S
  obtain ⟨B, v, u⟩ := diagonal_entry ha' h
  obtain ⟨C, t, e, z⟩ := v.clear ha' u Finset.univ
  refine ⟨C, t.det, ?_, t.back⟩
  intro j hj i
  by_cases m : j = a
  · subst j
    by_cases q : i = a
    · subst i
      rw [one_apply_eq, e]
    rw [one_apply_ne q, z i (Finset.mem_univ _) q]
  exact t.fixed j (by simp [m, hj]) i

theorem remaining (S : Finset I) (A : Matrix I I ℤ) (d : A.det = 1)
    (f : Fixed S A) : Depth.Word 1 A := by
  induction S using Finset.induction_on generalizing A with
  | empty =>
    have e : A = 1 := by
      ext i j
      exact f j (Finset.notMem_empty _) i
    rw [e]
    exact Depth.Word.empty
  | @insert a S _ ih =>
    obtain ⟨C, t⟩ := finish (initial d f)
    exact t.back (ih C t.det t.fixed)

theorem integer (d : A.det = 1) : Depth.Word 1 A :=
  remaining Finset.univ A d (by intro j hj; exact (hj (Finset.mem_univ _)).elim)

end WilliamsSSE.Paper.IntegralReduction
