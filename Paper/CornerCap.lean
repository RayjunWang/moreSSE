import Paper.CornerCut

/-! # One polynomial-bit box serving all the nilpotent layers -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Corner
open WilliamsSSE.Order
variable {E F : Type} [Ring E] [Ring F] {Λ : Subring E} {Ω : Subring F}
  {e f g x y z t : E} {n m k j h : ℕ} {π : E →+* F}
variable {O : Object Λ z e} {u v : Loop O} {I : Ideal E}
  {P : Subgroup (Loop O)}
variable [Algebra ℚ E] {s : ℕ} {o : Module.Basis (Fin s) ℚ E}
open Module WilliamsSSE.Lattice
variable {K : Submodule ℚ E} {H B r : ℕ}

def ceiling (s r H h : ℕ) := H*(1+s*s*H*r)^h
def cap (s r B H h : ℕ) := s*projected s r B (ceiling s r H h)

theorem ceiling_le (s r H : ℕ) (p : k ≤ h) : productSize s r H k ≤ ceiling s r H h := by
  have a : productSize s r H k = H*(s*s*H*r)^k := by
    induction k with
    | zero => simp [productSize]
    | succ k ih => rw [productSize,ih (by omega),norm,pow_succ];ring
  rw [a]
  exact Nat.mul_le_mul_left _ ((Nat.pow_le_pow_left (Nat.le_add_left _ 1) k).trans
    (Nat.pow_le_pow_right (by omega) p))

theorem cap_le (s r B H : ℕ) (p : k ≤ h) :
    s * projected s r B (productSize s r H k) ≤ cap s r B H h := by
  have a := ceiling_le s r H p
  unfold cap projected norm
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
    (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _
      (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ a))))))

def mulBits (s r H B : ℕ) := s+(B+(s+(H+r)))
def capBits (s h u v t : ℕ) :=
  let c := t+(0+(s+s+t+u)+1)*h
  s+mulBits s u (mulBits s u v c) v

theorem mul_bits {u v t : ℕ} (s : ℕ)
    (a : Forms.Fits r u) (b : Forms.Fits H v) (c : Forms.Fits B t) :
    Forms.Fits (norm s r H B) (mulBits s u v t) :=
  (Forms.count s).mul (c.mul ((Forms.count s).mul (b.mul a)))

theorem cap_bits {u v t : ℕ} (s h : ℕ)
    (a : Forms.Fits r u) (b : Forms.Fits B v) (c : Forms.Fits H t) :
    Forms.Fits (cap s r B H h) (capBits s h u v t) := by
  have n := Forms.count s
  have d := c.mul ((Forms.oneBit.add (((n.mul n).mul c).mul a)).pow h)
  exact n.mul (mul_bits s a (mul_bits s a b d) b)

end WilliamsSSE.Paper.Corner
end
