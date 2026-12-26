import Paper.ReturnPull

/-!
# Label groups for families of matched primitive returns
-/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.ReturnLabels
open WilliamsSSE.Signed (Mat)
open Stationary

variable {I J K : Type}

/-- Rank, return matrix and chosen period cutoff at each component.
The formulas do not require a nonempty family. -/
structure Data (I : Type) where
  size : I → ℕ
  base : (i : I) → Mat (size i) (size i)
  level : I → ℕ

abbrev Data.Label (X : Data I) := (i : I) → Values (X.base i) (X.level i)

/-- The data obtained after matching components, aligning phases and
choosing equal cutoffs at matched returns. -/
structure Matching (X : Data I) (Y : Data J) where
  perm : I ≃ J
  equal : ∀ i, X.level i = Y.level (perm i)
  arrows : ∀ i, Actions (X.base i) (Y.base (perm i))

variable {X : Data I} {Y : Data J} {Z : Data K}

def Matching.next (a : Matching X Y) (b : Matching Y Z) : Matching X Z where
  perm := a.perm.trans b.perm
  equal i := (a.equal i).trans (b.equal (a.perm i))
  arrows i := compose (a.arrows i) (b.arrows (a.perm i))

def beta (a : Matching X Y) : X.Label :=
  fun i => value (X.level i) (a.arrows i)

def pull (a : Matching X Y) : Y.Label ≃+ X.Label where
  toEquiv := (Equiv.piCongr a.perm
    (fun i => (along (a.arrows i) (a.equal i)).symm.toEquiv)).symm
  map_add' x y := by
    funext i
    exact map_add (along (a.arrows i) (a.equal i)) (x (a.perm i)) (y (a.perm i))

theorem pull_at (a : Matching X Y) (z : Y.Label) (i : I) :
    pull a z i = along (a.arrows i) (a.equal i) (z (a.perm i)) := rfl

end WilliamsSSE.Paper.ReturnLabels
end
