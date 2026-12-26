import Paper.DeleteWidth

/-! # A simultaneous budget for every prefix of transient elimination -/
set_option autoImplicit false
namespace WilliamsSSE.Paper.Prescription
open Matrix Williams Williams.PositiveDelay WilliamsSSE.Linear
open Williams.Components hiding Allowed Recurrent Phases
variable {I J K : Type} [Fintype I] [Fintype J] [LinearOrder I] [LinearOrder J]
    {A : Matrix I I ℕ} {B : Matrix J J ℕ} {U : Matrix I J ℕ} {V : Matrix J I ℕ}
    {g : I → ℕ} {h : J → ℕ} {l k p m n : ℕ} {X : Matrix I J ℤ} {Y : Matrix J I ℤ}
variable {a b c d r s : ℕ} {t : I}

def slope (d a : ℕ) := d+a
def offset (d a k : ℕ) := (slope d a+2)*k
def height (d a : ℕ) := offset d a d+slope d a+1
def total (d a r k : ℕ) := r+(d+height d a)*k

structure Stage (A : Matrix I I ℕ) (B : Matrix J J ℕ) (X : Matrix I J ℤ)
    (d a r k : ℕ) : Prop where
  budget : Fintype.card I + Fintype.card J + k ≤ d
  left : Growth A (slope d a) (offset d a k)
  right : Growth B (slope d a) (offset d a k)
  rectangle : Width X (total d a r k)

theorem start (f : ∀ i j, A i j ≤ 2^a) (g : ∀ i j, B i j ≤ 2^a)
    (v : Width X r) (b : Fintype.card I + Fintype.card J ≤ d) :
    Stage A B X d a r 0 := by
  refine ⟨b,?_,?_,?_⟩
  · simpa [offset] using Growth.initial f (show Fintype.card I + a ≤ slope d a by unfold slope;omega)
  · simpa [offset] using Growth.initial g (show Fintype.card J + a ≤ slope d a by unfold slope;omega)
  · simpa [total] using v

theorem offset_next (d a k : ℕ) : offset d a (k+1) = offset d a k+slope d a+2 := by
  unfold offset
  rw [Nat.mul_succ,← Nat.add_assoc]

theorem total_next (d a r k : ℕ) : total d a r (k+1) = total d a r k + d + height d a := by
  unfold total
  rw [Nat.mul_succ]
  omega

theorem Growth.increase (f : Growth A a b) (e : b ≤ c) : Growth A a c :=
  fun p i j => (f p i j).trans (Nat.pow_le_pow_right (by decide) (by omega))

theorem Stage.cap (h : Stage A B X d a r k) : offset d a k+slope d a+1 ≤ height d a := by
  have b := h.budget
  unfold height offset
  have v := Nat.mul_le_mul_left (slope d a+2) (show k ≤ d by omega)
  omega

end WilliamsSSE.Paper.Prescription
