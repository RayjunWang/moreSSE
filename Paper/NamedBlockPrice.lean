import Paper.NamedPackaging

/-! # The charge of a coded permutation agrees with its orbit statistic -/
set_option autoImplicit false
section
namespace WilliamsSSE.Paper.Named
open Williams Williams.PositiveDelay Williams.Components Stationary Matrix
open WilliamsSSE.Signed (Mat Chain)
variable {m n p k j q i N c d : ℕ} {A : Mat m m} {B : Mat n n} {D₁ : Mat p p}
  {U : Mat m n} {V : Mat n m} {P : Mat n p}
  {X : ZMat m n} {Y : ZMat n m} {Z : ZMat n p} {u v : SG.Vector N}
open Periods Orbits
variable [NeZero d]

def flipCost (N : ℕ) (p : Block d A B) (x y : Bases d A) :=
  if before x y ∧ before (p.1 y) (p.1 x) then SG.sign N d else 0

theorem flip_eq (p : Block d A B) (h : valid p=true) (x y : Bases d A) :
    flipCost N p x y = Orbits.inv (SG.sign N d) (arrange p h) x y := by
  unfold flipCost Orbits.inv
  apply same_ite
  rw [before_iff,before_iff]
  exact Iff.rfl

def blockSum (N : ℕ) (p : Block d A B) (F : Fintype (Bases d A)) : SG.Vector N :=
  letI := F
  SG.rotation N d (∑ x, p.2.2 x) + ∑ x, ∑ y, flipCost N p x y

def blockPrice (N : ℕ) (p : Block d A B) : SG.Vector N :=
  blockSum N p (bases d A)

theorem blockPrice_eq (N : ℕ) (p : Block d A B) (h : valid p=true) :
    blockPrice N p = (applyBlock p h).cost (SG.rotation N d) (SG.sign N d) := by
  rw [applyBlock,Iso.cost_arrange]
  have e : bases d A = (wheel d A).numbered := Subsingleton.elim _ _
  rw [blockPrice,e]
  simp only [blockSum,Orbits.sign,flip_eq p h]

end WilliamsSSE.Paper.Named
end
