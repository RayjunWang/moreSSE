import Paper.LongAvoid

/-! # Summing all powers of the matrix of allowed edges -/
set_option autoImplicit false
section
namespace WilliamsSSE.Paper.Words.Long
open Williams Williams.Components Williams.PositiveDelay Matrix Finset
open scoped Classical
variable {a h k t l : ℕ}


def total (t a h : ℕ) := ∑ k ∈ range (t+3), avoiding t a h ^ k

theorem total_rec (t a h : ℕ) :
    total t a h = avoiding t a h * total t a h + 1 := by
  have b : avoiding t a h ^ (t+3) = 0 := by
    ext i j
    exact no_long_path i j (Nat.lt_succ_self _)
  have q := sum_range_succ' (fun k => avoiding t a h ^ k) (t+3)
  rw [sum_range_succ,b,add_zero,pow_zero] at q
  simp only [total,Finset.mul_sum,← pow_succ']
  exact q

theorem total_last (t a h : ℕ) : total t a h z z = 1 := by
  rw [total_rec,Matrix.add_apply,Matrix.mul_apply,Matrix.one_apply_eq]
  have e (j : V t) : avoiding t a h z j = 0 := by
    rcases j with j|j
    · fin_cases j <;> simp [avoiding,G,core,z,y]
    simp [avoiding,G,z,y]
  simp [e]

theorem total_row (i : Fin t) : total t a h (extra i) z =
    1 + ∑ j, if i < j then total t a h (extra j) z else 0 := by
  conv => lhs; rw [total_rec]
  rw [Matrix.add_apply,Matrix.mul_apply,Fintype.sum_sum_type]
  have e (j : Fin t) : avoiding t a h (extra i) (extra j) = if i < j then 1 else 0 := by
    by_cases p : i = j <;> simp [avoiding,G,extra,y,p]
  simp only [e,ite_mul,one_mul,zero_mul]
  have d : ∑ j : Fin 3, avoiding t a h (extra i) (.inl j) * total t a h (.inl j) z = 1 := by
    simp [Fin.sum_univ_succ,avoiding,G,extra,y]
    exact total_last t a h
  rw [d,Matrix.one_apply_ne (by simp [extra,z]),add_zero]

end WilliamsSSE.Paper.Words.Long
end
