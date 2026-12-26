import Paper.PhaseSource

/-! # The two idempotents and return time on a block sum -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.PhaseColor
open WilliamsSSE.Order Corner
variable {E F P : Type} [Ring E] [Ring F] {Λ : Subring E} {Ω : Subring F}
  {e f x y z : E} {π : E →+* F} {h : ℕ} {μ : E → ℝ}
open Module Matrix Williams.PositiveDelay WilliamsSSE.Filtered
variable {J K : Type} [Fintype J] [DecidableEq J] [Fintype K] [DecidableEq K]
  [PartialOrder P] {A : Matrix J J ℕ} {D : Matrix K K ℕ} {l : J → P} {r : K → P}
  {q c n : ℕ} {a : Linear.Frame A l q} {b : Linear.Frame D r q}

theorem clock_sum (A : Matrix J J ℕ) (D : Matrix K K ℕ) :
    timeOf (combined A D)=fromBlocks (timeOf A) 0 0 (timeOf D) := by
  unfold timeOf
  rw [combined_int]
  ext (i|i) (j|j) <;> simp [up_apply,diagPair]

theorem clock_q (a : Linear.Frame A l q) (b : Linear.Frame D r q) :
    up (port a b).val=timeOf (combined A D)^q := by
  rw [timeOf,combined_int,← map_pow]
  rfl

theorem first (A : Matrix J J ℕ) (D : Matrix K K ℕ) (l : J → P) (r : K → P) :
    up (Filtered.fst A D l r).val=fromBlocks 1 0 0 0 := by
  ext (i|i) (j|j) <;> simp [up_apply,Filtered.fst,Matrix.one_apply]

theorem leading (U : Matrix (J ⊕ K) (J ⊕ K) ℚ) (k : ℕ) :
    ((timeOf (combined A D))^k*U).toBlocks₁₁=(timeOf A)^k*U.toBlocks₁₁ := by
  conv_lhs => arg 1;rhs;rw [← fromBlocks_toBlocks U]
  simp [clock_sum,fromBlocks_diagonal_pow,fromBlocks_multiply]

theorem source_time (a : Linear.Frame A l q) (b : Linear.Frame D r q)
    (U : Matrix (J ⊕ K) (J ⊕ K) ℚ) :
    (up (port a b).val^c*U).toBlocks₁₁=up (ints A^q)^c*U.toBlocks₁₁ := by
  rw [clock_q,← pow_mul,leading,map_pow,← pow_mul]

end WilliamsSSE.Paper.PhaseColor
end
