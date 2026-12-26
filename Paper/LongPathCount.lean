import Paper.LongWalkSum

/-! # The path number in the exponential family -/
set_option autoImplicit false
section
namespace WilliamsSSE.Paper.Words.Long
open Williams Williams.Components Williams.PositiveDelay Matrix Finset
open scoped Classical
variable {a h k t l : ℕ}


theorem path_count (t a h : ℕ) : total t a h x z = paths t a h := by
  have j := triangular 1 (fun i => total t a h (extra i) z)
    (fun i => total_row i)
  rw [mul_one] at j
  conv => lhs; rw [total_rec]
  have p : ∑ i : Fin 3, avoiding t a h x (.inl i)*total t a h (.inl i) z = h := by
    simp [Fin.sum_univ_succ,avoiding,G,core,x,y]
    rw [show total t a h (.inl 2) z = 1 from total_last ..,mul_one]
  have e (i : Fin t) : avoiding t a h x (extra i) = a := by simp [avoiding,G,x,y,extra]
  rw [Matrix.add_apply,Matrix.mul_apply,Fintype.sum_sum_type,p,
    Matrix.one_apply_ne (by simp [x,z]),add_zero]
  simp only [extra] at j e
  rw [paths,← j,Finset.mul_sum]
  simp only [e]

theorem path_series (t a h : ℕ) :
    (∑ k ∈ range (t+3), (avoiding t a h ^ k) x z) = h+a*(2^t-1) ∧
    ∀ k ≥ t+3, (avoiding t a h ^ k) x z = 0 := by
  have c := path_count t a h
  unfold total at c
  rw [Matrix.sum_apply] at c
  exact ⟨c,fun _ b => no_long_path _ _ b⟩

end WilliamsSSE.Paper.Words.Long
end
