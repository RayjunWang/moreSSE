import Paper.LongPathCount
import Paper.LanguageEntropy

/-! # The actual edge languages in the minimum-length examples -/
set_option autoImplicit false
section
namespace WilliamsSSE.Paper.Words.Long
open Williams Williams.Components Williams.PositiveDelay Matrix Finset
open scoped Classical
variable {a h k t l : ℕ}


theorem language_entropy (t a h : ℕ) (ha : 0 < a) (hh : 0 < h) :
    Language.EntropyZero (G t a h) ∧ Language.EntropyZero base := by
  exact ⟨Language.entropy_zero (full (.inl ha)) (exact_paths t a h ha hh).1,
    Language.entropy_zero (full (.inr rfl)) base_entropy⟩

end WilliamsSSE.Paper.Words.Long
end
