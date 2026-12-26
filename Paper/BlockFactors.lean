import SSE

/-!
# Forward and reverse factors at a cut between two groups of vertices
-/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.BlockCuts
open Matrix Williams.Components Williams.Action
variable {I J L : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

variable (C : Matrix I I ℕ) (X : Matrix I J ℕ) (D : Matrix J J ℕ)

theorem prefix_pair :
    tri 1 X D * tri C 0 (1 : Matrix J J ℕ) = tri C X D ∧
    tri C 0 (1 : Matrix J J ℕ) * tri 1 X D = tri C (C*X) D := by
  simp [tri_mul]

theorem suffix_pair :
    tri 1 0 D * tri C X 1 = tri C X D ∧
    tri C X 1 * tri 1 0 D = tri C (X*D) D := by
  simp [tri_mul]

theorem prefix_word : Williams.Action.Word (tri C X D) (tri C (C*X) D) (tri 1 X D) :=
  Williams.Action.Word.step _ _ (prefix_pair C X D).1 (prefix_pair C X D).2

theorem suffix_word : Williams.Action.Word (tri C X D) (tri C (X*D) D) (tri 1 0 D) :=
  Williams.Action.Word.step _ _ (suffix_pair C X D).1 (suffix_pair C X D).2

end WilliamsSSE.Paper.BlockCuts
end
