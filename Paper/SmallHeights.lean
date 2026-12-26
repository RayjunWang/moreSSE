import Paper.SmallTen
import Paper.SmallNine

/-! # Uniform bounds on the actual coefficients at every degree -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.SmallGraphs
open Williams WilliamsSSE.Bridge Polynomial Matrix
open Factorial WilliamsSSE.Periods
open Williams.Components

theorem height {c : PairTable} (l : ∀ i j, (c i j).length ≤ 10)
    (h : ∀ i j, ∀ n : Fin 10, |(c i j).getD n.val 0| ≤ 2) (i j : Fin 2) (n : ℕ) :
    |((twoRows c-1) i j).coeff n| ≤ 2 := by
  rw [twoRows,add_sub_cancel_left,Matrix.of_apply]
  cases n with
  | zero => rw [poly_zero];decide
  | succ n =>
    rw [poly_coeff]
    by_cases e : n < 10
    · exact h _ _ ⟨n,e⟩
    rw [beyond 0 ((l i j).trans (le_of_not_gt e))]
    decide

theorem height_nine (i j : Fin 2) (n : ℕ) : |((oddWord-1) i j).coeff n| ≤ 2 := by
  rw [nine_product]
  exact height (by decide +kernel) (by decide +kernel) _ _ _

theorem height_ten (i j : Fin 2) (n : ℕ) :
    |((plusWord-1) i j).coeff n| ≤ 2 ∧ |((plusWord.adjugate-1) i j).coeff n| ≤ 2 := by
  rw [ten_product,ten_inverse]
  constructor <;> exact height (by decide +kernel) (by decide +kernel) _ _ _

theorem reverse_words :
    plusWord * twoRows other = 1 ∧ twoRows other * plusWord = 1 := by
  rw [ten_product,← ten_inverse,mul_adjugate,adjugate_mul,plus_label.det,one_smul]
  exact ⟨rfl,rfl⟩

end WilliamsSSE.Paper.SmallGraphs
end
