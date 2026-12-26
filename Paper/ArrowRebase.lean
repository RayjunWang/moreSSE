import Paper.ArrowLaws

/-!
# Changing the simultaneous normalizer for equal reductions
-/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.PresentationArrow
open Williams Williams.Restriction Williams.Restriction.Stable
open Williams.Restriction.Truncation Williams.Congruence Williams.Congruence.Slots
open WilliamsSSE.Bridge Matrix Polynomial
variable {I : Type} [Fintype I] [DecidableEq I] {e : I ↪ ℕ} {k : ℕ}
  {P Q T : Matrix I I Z}

variable {x y : Frame k e P}

theorem Frame.Matches.same (s : x.Matches y) : project x.W = project y.W := by
  apply Equiv.Perm.ext
  intro f
  funext i
  by_cases m : ∃ j, e j = i
  · obtain ⟨j,rfl⟩ := m
    exact congrFun ((x.block.rows f).trans (y.block.rows f).symm) j
  · exact s i (fun j h => m ⟨j,h⟩) f

def Frame.rebase (x : Frame k e P)
    (r : (Truncation.reduce k).mapMatrix P = (Truncation.reduce k).mapMatrix Q) :
    Frame k e Q where
  W := x.W
  block := by rw [← r]; exact x.block

theorem Frame.both (x : Frame k e P)
    (r : (Truncation.reduce k).mapMatrix P = (Truncation.reduce k).mapMatrix Q) :
    x.Matches (x.rebase r) := fun _ _ _ => rfl

theorem Arrow.independent (a : Arrow e P Q) (h : 0 < k)
    (r : (Truncation.reduce k).mapMatrix P = (Truncation.reduce k).mapMatrix Q)
    (s : x.Matches y) :
    a.charge h (x.both r) = a.charge h (y.both r) :=
  a.common h _ _ rfl rfl s.same

end WilliamsSSE.Paper.PresentationArrow
end
