import Paper.Layout
import Mathlib.Data.Fintype.BigOperators

/-! # Physical layouts of variable-length columns -/
set_option autoImplicit false
noncomputable section
namespace SSEID.Hill
open Game Binding Circuit Rates Finset
open scoped Classical
variable {X Y Z J : Type} {m n k d a b c : ℕ} {S : Code X}

variable [Fintype J]

abbrev Ragged (l : J → ℕ) := ∀ j, Vec (l j)
def gridCode (l : J → ℕ) : Code (Ragged l) :=
  ⋃ j, read (fun p => p j) (coord (l j))

def orderBits (l : J → ℕ) : (Σ j, Fin (l j)) ≃ Fin (∑ j, l j) :=
  Fintype.equivFinOfCardEq (by rw [Fintype.card_sigma]; simp)

def concatenate (l : J → ℕ) : Ragged l ≃ Vec (∑ j, l j) where
  toFun u i := let p := (orderBits l).symm i; u p.1 p.2
  invFun x j i := x (orderBits l ⟨j,i⟩)
  left_inv := by
    intro u
    funext j i
    change (fun z : Σ j, Fin (l j) => u z.1 z.2)
      ((orderBits l).symm (orderBits l ⟨j,i⟩)) = _
    rw [Equiv.symm_apply_apply]
  right_inv := by
    intro x
    funext i
    change x (orderBits l ((orderBits l).symm i)) = _
    rw [Equiv.apply_symm_apply]

theorem ragged_layout (l : J → ℕ) : Layout (gridCode l) (concatenate l) := by
  constructor
  · intro i
    let p := (orderBits l).symm i
    exact Set.mem_iUnion.mpr ⟨p.1,_,⟨p.2,rfl⟩,rfl⟩
  intro w hw
  obtain ⟨j,_,⟨i,rfl⟩,rfl⟩ := Set.mem_iUnion.mp hw
  refine .inr ⟨orderBits l ⟨j,i⟩,?_⟩
  funext x
  change bit (x j i) = bit ((fun z : Σ j, Fin (l j) => x z.1 z.2)
    ((orderBits l).symm (orderBits l ⟨j,i⟩)))
  rw [Equiv.symm_apply_apply]

end SSEID.Hill
end
