import Paper.CornerExactFix
import Paper.CornerChain

/-! # Coordinate bounds for individual vertices of the two convex hulls -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Corner
open WilliamsSSE.Order Module
variable {E F : Type} [Ring E] [Ring F] {Λ : Subring E} {Ω : Subring F}
  {e f g x y z t : E} {n m k j h : ℕ} {π : E →+* F}
variable {O : Object Λ z e} {u v : Loop O} {I : Ideal E}
variable [Algebra ℚ E] {s H B r L : ℕ} {o : Basis (Fin s) ℚ E}

theorem limited.neg (p : limited o H x) : limited o H (-x) := by
  intro i
  simpa only [map_neg,Finsupp.neg_apply,abs_neg] using p i

theorem limited.tail (p : limited o H x) (a : Forms.ProductBound o r) (h : ℕ) :
    limited o (ceiling s r H h) (Corner.tail x h) := by
  induction h with
  | zero => intro i; simp [Corner.tail]
  | succ k ih =>
    rw [Corner.tail,sub_eq_add_neg]
    exact (p.neg.add (mul_size a ih p).neg).mono (height_next ..)

def atomBits (s h α β δ : ℕ) := β+(δ+(0+(s+s+δ+α)+1)*h)+1

theorem atom_bits {α β δ : ℕ} (s h : ℕ) (a : Forms.Fits r α) (b : Forms.Fits B β)
    (c : Forms.Fits H δ) : Forms.Fits (B+ceiling s r H h) (atomBits s h α β δ) := by
  have n := Forms.count s
  exact b.add (c.mul ((Forms.oneBit.add (((n.mul n).mul c).mul a)).pow h))

end WilliamsSSE.Paper.Corner
end
