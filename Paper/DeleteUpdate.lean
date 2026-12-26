import Paper.DeleteStage

/-! # Preservation of the simultaneous budget for both deletions -/
set_option autoImplicit false
namespace WilliamsSSE.Paper.Prescription
open Matrix Williams Williams.PositiveDelay WilliamsSSE.Linear
open Williams.Components hiding Allowed Recurrent Phases
variable {I J K : Type} [Fintype I] [Fintype J] [LinearOrder I] [LinearOrder J]
    {A : Matrix I I ℕ} {B : Matrix J J ℕ} {U : Matrix I J ℕ} {V : Matrix J I ℕ}
    {g : I → ℕ} {h : J → ℕ} {l k p m n : ℕ} {X : Matrix I J ℤ} {Y : Matrix J I ℤ}
variable {a b c d r s : ℕ} {t : I}

theorem Stage.first_step (h : Stage A B X d a r k) (v : t ∈ transient (ints A)) :
    Stage (lastFactor A t * firstFactor A t) B (ints (lastFactor A t) * X) d a r (k+1) := by
  have ht : Fintype.card (Other t) < Fintype.card I :=
    Fintype.card_subtype_lt (p := fun x => x ≠ t) (x := t) (by simp)
  have b := h.budget
  refine ⟨by omega,?_,?_,?_⟩
  · rw [offset_next]
    exact h.left.delete v
  · rw [offset_next]
    exact h.right.increase (by omega)
  rw [total_next]
  have bound := h.cap
  exact ((h.left.last t).mul h.rectangle).weaken (by omega)

theorem Stage.last_step {y : J} (h : Stage A B X d a r k) (v : y ∈ transient (ints B)) :
    Stage A (lastFactor B y * firstFactor B y) (X * ints (firstFactor B y)) d a r (k+1) := by
  have ht : Fintype.card (Other y) < Fintype.card J :=
    Fintype.card_subtype_lt (p := fun x => x ≠ y) (x := y) (by simp)
  have b := h.budget
  refine ⟨by omega,?_,?_,?_⟩
  · rw [offset_next]
    exact h.left.increase (by omega)
  · rw [offset_next]
    exact h.right.delete v
  rw [total_next]
  have bound := h.cap
  exact (h.rectangle.mul (h.right.first y)).weaken (by omega)

theorem Stage.sizes (h : Stage A B X d a r k) :
    (∀ i j, A i j ≤ 2^height d a) ∧ (∀ i j, B i j ≤ 2^height d a) ∧
    Width X (total d a r d) := by
  have b := h.budget
  have q := h.cap
  have z : 2^(offset d a k+slope d a) ≤ 2^height d a :=
    Nat.pow_le_pow_right (by decide) (by omega)
  refine ⟨fun i j => (h.left.entries i j).trans z,fun i j => (h.right.entries i j).trans z,?_⟩
  apply h.rectangle.weaken
  unfold total
  have l := Nat.mul_le_mul_left (d+height d a) (show k ≤ d by omega)
  omega

end WilliamsSSE.Paper.Prescription
