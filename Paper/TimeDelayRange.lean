import Paper.TimeWitnessLag
import Paper.DelayRangeBits

/-! # One polynomial in the data size and the word length for the delay search -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Fast.Witness
open Williams.PositiveDelay Matrix
open ShortLag (digits)
open Machine.Binary
variable {m n k l a b t r d : ℕ}

open Words.Delay

def delayBudget (r : ℕ) := bits r r r r + 1

theorem delay_cost : Costed delayBudget := by
  unfold delayBudget bits weightBits limitBits Pivot.inverseBits
  repeat' first | exact Costed.index | apply Costed.const | apply Costed.add | apply Costed.mul

theorem search_digits (x : Triple) (e : tripleSize x + k ≤ r) :
    digits (byMinor x.1.2 x.2.1.2 x.2.2 k) ≤ delayBudget r := by
  obtain ⟨a,b,h,g,v⟩ := sizes x (r:=r) (by omega)
  apply (width_of (byMinor_bits h g v)).trans
  have d : k ≤ r := by omega
  unfold delayBudget bits weightBits limitBits Pivot.inverseBits
  dsimp only
  gcongr

theorem search_limit :
    ∃ P : Polynomial ℕ, ∀ x : Triple, ∀ k,
      digits (byMinor x.1.2 x.2.1.2 x.2.2 k) ≤ P.eval (tripleSize x+k) := by
  obtain ⟨P,u⟩ := delay_cost
  exact ⟨P,fun x k => (search_digits x le_rfl).trans (u _)⟩

end WilliamsSSE.Paper.Fast.Witness
end
