import Paper.ForbiddenSum

/-! # Support and delayed monomials -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Forbidden
open Williams Williams.Rounding Williams.Crossing
variable {k m n j : ℕ} {a h x y : ℝ}
open Polynomial
local notation "S" => Rounding.S
local notation "P" => Polynomial ℝ
variable {p q u : Polynomial ℝ} {f g : Rounding.S}

def Ends (n : ℕ) (p : P) : Prop := ∀ j, n ≤ j → p.coeff j = 0

theorem Ends.mono (h : Ends n p) (e : n ≤ m) : Ends m p :=
  fun j le => h j (e.trans le)

theorem Ends.zero (n : ℕ) : Ends n 0 := fun _ _ => coeff_zero _

theorem Ends.neg (s : Ends n p) : Ends n (-p) := by
  intro j e
  rw [coeff_neg,s j e,neg_zero]

theorem Ends.sub (s : Ends n p) (t : Ends n q) : Ends n (p-q) := by
  intro j e
  rw [coeff_sub,s j e,t j e,sub_zero]

theorem Ends.add (s : Ends n p) (t : Ends n q) : Ends n (p+q) := by
  intro j e
  rw [coeff_add,s j e,t j e,add_zero]

theorem Ends.const (s : Ends n p) (x : ℝ) : Ends n (C x * p) := by
  intro j e
  rw [coeff_C_mul,s j e,mul_zero]

theorem Ends.shift (s : Ends n p) (k : ℕ) : Ends (k+n) (z^k*p) := by
  intro j e
  rw [z_pow,mul_assoc,coeff_C_mul,coeff_X_pow_mul',if_pos (by omega),s _ (by omega),mul_zero]

theorem Ends.power (hn : n < m) : Ends m (X^n) := by
  intro j e
  rw [coeff_X_pow,if_neg (by omega)]

theorem Ends.geom (x : ℝ) (n : ℕ) : Ends n (Forbidden.geom x n) := by
  intro j e
  rw [geom_at,if_neg (by omega)]

theorem shifted (p : P) (n : ℕ) : Deep n ((z^n*p:P):S) := by
  rw [z_pow,mul_comm (C _),mul_assoc,Polynomial.coe_mul,Polynomial.coe_pow,Polynomial.coe_X]
  exact (Deep.xpow n).mul_right _

theorem term (p : P) (n j : ℕ) :
    (z^n*p).coeff j = if n ≤ j then 2^n*p.coeff (j-n) else 0 := by
  rw [z_pow,mul_assoc,coeff_C_mul,coeff_X_pow_mul',mul_ite,mul_zero]

end WilliamsSSE.Paper.Forbidden
end
