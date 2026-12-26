import Paper.CountCutoff
import Paper.RegisterWalker
import Paper.RegisterNodes

/-! # Rectangles in a common square with zero padding -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Machine
open Polynomial
variable {X Y Z : Type} {n f g a b : X → ℕ}
variable {Γ : View X} {Δ : View Y} {Θ : View Z}
open Matrix Williams Williams.PositiveDelay
namespace Journey
variable {m n r k l b d i j : ℕ} {F G H : Board m}

def embed (p : r ≤ m) : Matrix (Fin m) (Fin r) ℤ :=
  Matrix.of fun i j => if Fin.castLE p j=i then 1 else 0

theorem retract (p : r ≤ m) : (embed p)ᵀ * embed p = 1 := by
  ext i j
  simp [Matrix.mul_apply,embed,(Fin.castLE_injective p).eq_iff,Matrix.one_apply,eq_comm]

theorem embed_self : embed (le_refl m) = 1 := by
  ext i j
  simp [embed,Matrix.one_apply,eq_comm]

theorem embed_good (p : r ≤ m) : Good (embed p) := by
  intro i j
  simp only [embed,Matrix.of_apply]
  split <;> decide

def pad (p : r ≤ m) (q : k ≤ m) (R : Pivot.Z r k) : Board m :=
  embed p * R * (embed q)ᵀ

theorem pad_mul (p : r ≤ m) (q : k ≤ m) (s : l ≤ m) (R : Pivot.Z r k) (S : Pivot.Z k l) :
    pad p q R * pad q s S = pad p s (R*S) := by
  rw [pad,pad,pad,Matrix.mul_assoc,← Matrix.mul_assoc _ (embed q * S),
    ← Matrix.mul_assoc (embed q)ᵀ,retract,Matrix.one_mul]
  simp only [Matrix.mul_assoc]

theorem pad_self (A : Board m) : pad le_rfl le_rfl A = A := by simp [pad,embed_self]

theorem pad_good (p : r ≤ m) (q : k ≤ m) {R : Pivot.Z r k} (h : Good R) : Good (pad p q R) :=
  ((embed_good p).mul h).mul (fun i j => embed_good q j i)

theorem pad_read (p : r ≤ m) (q : k ≤ m) (R : Pivot.Z r k) (i : Fin r) (j : Fin k) :
    pad p q R (Fin.castLE p i) (Fin.castLE q j) = R i j := by
  simp [pad,Matrix.mul_apply,embed,(Fin.castLE_injective p).eq_iff,(Fin.castLE_injective q).eq_iff]

theorem leading_pad (p : r ≤ m) (T : Board r) : leading (pad p p T) p = T :=
  Matrix.ext fun _ _ => pad_read _ _ _ _ _

end Journey

end WilliamsSSE.Paper.Machine
end
