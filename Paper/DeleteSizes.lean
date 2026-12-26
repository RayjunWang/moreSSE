import Paper.DeleteUpdate
import Paper.PrescribeReduce

/-! # Size bounds for both stages of taking matched blocks -/
set_option autoImplicit false
namespace WilliamsSSE.Paper.Prescription
open Matrix Williams Williams.PositiveDelay WilliamsSSE.Linear
open Williams.Components hiding Allowed Recurrent Phases
variable {I J K : Type} [Fintype I] [Fintype J] [LinearOrder I] [LinearOrder J]
    {A : Matrix I I ℕ} {B : Matrix J J ℕ} {U : Matrix I J ℕ} {V : Matrix J I ℕ}
    {g : I → ℕ} {h : J → ℕ} {l k p m n : ℕ} {X : Matrix I J ℤ} {Y : Matrix J I ℤ}
variable {a b c d r s : ℕ} {t : I}

structure Size (d a r : ℕ) (A : Matrix I I ℕ) (B : Matrix J J ℕ) (X : Matrix I J ℤ) : Prop where
  budget : Fintype.card I + Fintype.card J ≤ d
  first : ∀ i j, A i j ≤ 2^a
  last : ∀ i j, B i j ≤ 2^a
  width : Width X r

def powerHeight (d a : ℕ) := (d+a)*d
def earlyHeight (d a r : ℕ) := d+(powerHeight d a+r)

theorem cap_power (f : ∀ i j, A i j ≤ 2^a) (h : Fintype.card I ≤ d) (e : p ≤ d) (i j : I) :
    (A^p) i j ≤ 2^powerHeight d a :=
  (Orbit.power_size f p i j).trans (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul (by omega) e))

attribute [local instance] Williams.PositiveDelay.edgesDec

theorem period_cap (A : Matrix I I ℕ) (o : I) : period A o ≤ Fintype.card I := by
  apply Finset.sup_le
  intro p hp
  exact Nat.le_of_lt_succ (Finset.mem_range.mp (Finset.mem_filter.mp hp).1)

theorem Size.power (h : Size d a r A B X) (hp : p ≤ d) :
    Size d (powerHeight d a) r (A^p) (B^p) X := by
  have b := h.budget
  exact ⟨b,cap_power h.first (by omega) hp,cap_power h.last (by omega) hp,h.width⟩

omit [LinearOrder J] in
theorem Size.diagonal (q : Size d a r A B X) (g : I → ℕ) (h : J → ℕ) (i : ℕ) :
    Size d a (earlyHeight d a r) (block g i i A) (block h i i B) (part g h i (early A X)) := by
  have v := q.budget
  have s : Fintype.card I ≤ d := by omega
  have t := cast_width (cap_power q.first s s)
  rw [ints_pow] at t
  have e : Width (early A X) (earlyHeight d a r) := (t.mul q.width).weaken
    (by unfold earlyHeight;omega)
  refine ⟨?_,fun x y => q.first x.val y.val,fun x y => q.last x.val y.val,e.block g h i⟩
  apply le_trans _ v
  exact Nat.add_le_add (Fintype.card_subtype_le _) (Fintype.card_subtype_le _)

end WilliamsSSE.Paper.Prescription
