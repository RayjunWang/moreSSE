import Paper.CutFinite

/-! # A canonical numbering of a fiber by the preceding vertices -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Machine
open Polynomial
variable {X Y Z : Type} {n f g a b : X → ℕ}
variable {Γ : View X} {Δ : View Y} {Θ : View Z}
open Matrix Williams Williams.PositiveDelay
variable {m l k q u η : X → ℕ}
  {A : ∀ x, Matrix (Fin (m x)) (Fin (m x)) ℕ}
  {B : ∀ x, Matrix (Fin (n x)) (Fin (n x)) ℕ}
  {U : ∀ x, Matrix (Fin (m x)) (Fin (n x)) ℤ}
  {V : ∀ x, Matrix (Fin (n x)) (Fin (m x)) ℤ}
open Finset
open Williams.Components hiding Allowed Recurrent Phases
variable {i j : ∀ x, Fin (m x)}
  {g : ∀ x, Fin (m x) → ℕ} {h : ∀ x, Fin (n x) → ℕ}

section
variable {m : ℕ} (g : Fin m → ℕ) (l : ℕ)

def cellRank (i : Fin m) := (univ.filter fun j => g j=l ∧ j < i).card

theorem cellRank_lt (i : Components.Cell g l) : cellRank g l i.val < Fintype.card (Components.Cell g l) := by
  rw [show Fintype.card (Components.Cell g l) = (univ.filter fun i => g i=l).card
    from Fintype.card_subtype _]
  apply card_lt_card
  constructor
  · intro j h
    exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp h).2.1⟩
  · intro h
    have v := h (mem_filter.mpr ⟨mem_univ i.val,i.property⟩)
    exact lt_irrefl _ (mem_filter.mp v).2.2

theorem cellRank_mono : StrictMono (fun i : Components.Cell g l => cellRank g l i.val) := by
  intro i j a
  apply card_lt_card
  constructor
  · intro x v
    obtain ⟨w,e,f⟩ := mem_filter.mp v
    exact mem_filter.mpr ⟨w,e,lt_trans f a⟩
  · intro h
    have v := h (mem_filter.mpr ⟨mem_univ i.val,i.property,a⟩)
    exact lt_irrefl _ (mem_filter.mp v).2.2

def numbering : Fin (Fintype.card (Components.Cell g l)) ≃ Components.Cell g l :=
  (Equiv.ofBijective (fun i => (⟨cellRank g l i.val,cellRank_lt g l i⟩ : Fin _))
    ((Fintype.bijective_iff_injective_and_card ..).mpr
      ⟨fun _ _ h => (cellRank_mono g l).injective (congrArg Fin.val h),by simp⟩)).symm

def atNumber (i : Fin (Fintype.card (Components.Cell g l))) : Fin m :=
  (numbering g l i).val

theorem atNumber_eq (i : Fin (Fintype.card (Components.Cell g l))) (j : Fin m) :
    atNumber g l i = j ↔ g j=l ∧ cellRank g l j = i.val := by
  have v : cellRank g l (atNumber g l i) = i.val :=
    congrArg Fin.val ((numbering g l).symm_apply_apply i)
  refine ⟨fun e => e ▸ ⟨(numbering g l i).property,v⟩,fun h => ?_⟩
  exact congrArg Subtype.val ((cellRank_mono g l).injective
    (show cellRank g l (numbering g l i).val = cellRank g l (⟨j,h.1⟩ : Components.Cell g l).val
      from v.trans h.2.symm))

end

end WilliamsSSE.Paper.Machine
end
