import Paper.PhaseFromBlocks
import Paper.CornerRealDelay

/-!
# Reading the two source row blocks of a delayed real matrix
-/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.PhaseColor
open WilliamsSSE.Order Corner Module Matrix Williams.PositiveDelay WilliamsSSE.Filtered
variable {E F P : Type} [Ring E] [Ring F] {Λ : Subring E} {Ω : Subring F}
  {e f z : E} {π : E →+* F} {h : ℕ}
variable {J K : Type} [Fintype J] [DecidableEq J] [Fintype K] [DecidableEq K]
  {A : Matrix J J ℕ} {D : Matrix K K ℕ}

def PositiveRows (A : Matrix J J ℕ) (D : Matrix K K ℕ)
    (j : ℕ) (X : Matrix (J ⊕ K) (J ⊕ K) ℝ) : Prop :=
  (∀ i l, 0 ≤ (realBoard (timeOf A)^j * X.submatrix Sum.inl id) i l) ∧
  (∀ i l, 0 ≤ (realBoard (timeOf D)^j * X.submatrix Sum.inr id) i l)

theorem split_time (A : Matrix J J ℕ) (D : Matrix K K ℕ) :
    realBoard (timeOf (combined A D)) =
      fromBlocks (realBoard (timeOf A)) 0 0 (realBoard (timeOf D)) := by
  ext (i|i) (j|j) <;> simp [realBoard,timeOf,combined,up,ints]

theorem read_rows {j : ℕ} {U : Matrix (J ⊕ K) (J ⊕ K) ℝ}
    (w : ∀ i l, 0 ≤ (realBoard (timeOf (combined A D))^j * U) i l) :
    PositiveRows A D j U := by
  rw [split_time,fromBlocks_diagonal_pow] at w
  constructor
  · intro i k
    simpa [mul_apply,Fintype.sum_sum_type] using w (.inl i) k
  · intro i k
    simpa [mul_apply,Fintype.sum_sum_type] using w (.inr i) k

end WilliamsSSE.Paper.PhaseColor
end
