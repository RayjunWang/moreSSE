import Paper.ArrowLaws

/-!
# Direct sums of self-comparisons
-/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.PresentationArrow
open Williams Williams.Restriction Williams.Restriction.Stable
open Williams.Restriction.Truncation Williams.Congruence Williams.Congruence.Slots
open WilliamsSSE.Bridge Matrix Polynomial
variable {I : Type} [Fintype I] [DecidableEq I] {e : I ↪ ℕ} {k : ℕ}
  {P Q T : Matrix I I Z}

namespace Arrow
variable {J : Type} [Fintype J] [DecidableEq J] {d : J ↪ ℕ} {U : Matrix J J Z}

def sum (a : Arrow e P P) (b : Arrow d U U) :
    Arrow (Joint.slots e d) (Joint.diagBlock P U) (Joint.diagBlock P U) where
  L := Joint.diagBlock a.L b.L
  D := Joint.diagBlock a.D b.D
  u := Joint.pack a.u b.u
  v := Joint.pack a.v b.v
  left := Joint.displays a.left b.left
  right := Joint.displays a.right b.right
  relation := by simp [Joint.diagBlock,fromBlocks_multiply,a.relation,b.relation]

def together (x : Frame k e P) (y : Frame k d U) :
    Frame k (Joint.slots e d) (Joint.diagBlock P U) where
  W := Joint.pack x.W y.W
  block := by rw [Joint.map]; exact Joint.preserves x.block y.block

theorem direct (a : Arrow e P P) (b : Arrow d U U) (h : 0 < k)
    (x : Frame k e P) (y : Frame k d U) :
    (a.sum b).charge h (together x y).refl = a.charge h x.refl + b.charge h y.refl := by
  apply Additive.toMul.injective
  apply Subtype.ext
  exact Joint.value (Truncation.reduce k) (aug h) (X := x.W) (Y := y.W)
    (z := a.u) (w := a.v) (u := b.u) (v := b.v) (a.central x.refl) (b.central y.refl)

end Arrow

end WilliamsSSE.Paper.PresentationArrow
end
