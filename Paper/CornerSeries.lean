import Paper.CornerInvisible

/-! # The finite inverse series respects the same convex bounds -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Corner
open WilliamsSSE.Order Module
variable {E F : Type} [Ring E] [Ring F] {Λ : Subring E} {Ω : Subring F}
  {e f g x y z t : E} {n m k j h : ℕ} {π : E →+* F}
variable {O : Object Λ z e} {u v : Loop O} {I : Ideal E}
  {P : Subgroup (Loop O)}
variable [Algebra ℚ E] {s H B r L : ℕ} {o : Basis (Fin s) ℚ E}
variable {G : Type} [Group G] [Finite G] {σ : Loop O →* G}

def tail (x : E) : ℕ → E
  | 0 => 0
  | n+1 => -x - tail x n*x

omit [Algebra ℚ E] in
theorem inverse_tail (a : Arrow e e x) (b : Arrow e e y)
    (u : y*(e+x)=e) (t : x^h=0) : y-e=tail x h := by
  have q : y-e= -x-(y-e)*x := by
    rw [mul_add,b.dst] at u
    rw [sub_mul,a.src]
    have d : y=e-y*x := eq_sub_iff_add_eq.mpr u
    conv_lhs => lhs; rw [d]
    abel
  have r (k : ℕ) : y-e-tail x k=(y-e)*(-x)^k := by
    induction k with
    | zero => rw [pow_zero,mul_one,tail,sub_zero]
    | succ k ih =>
      rw [pow_succ,← mul_assoc,← ih,tail,sub_mul,mul_neg,mul_neg]
      conv_lhs => lhs;rw [q]
      abel
  apply sub_eq_zero.mp
  rw [r,neg_pow,t,mul_zero,mul_zero]

theorem height_next (s r H k : ℕ) :
    H+norm s r (ceiling s r H k) H≤ceiling s r H (k+1) := by
  have p : H≤ceiling s r H k :=
    Nat.le_mul_of_pos_right H (by exact pow_pos (by omega) k)
  refine (Nat.add_le_add_right p _).trans (le_of_eq ?_)
  rw [norm,ceiling,ceiling,pow_succ]
  ring

theorem Rounded.tail_bound (m : Forms.ProductBound o r) (v : Rounded Λ o I e H x) (h : ℕ) :
    Rounded Λ o I e (ceiling s r H h) (tail x h) := by
  induction h with
  | zero => rw [tail];exact Rounded.zero
  | succ k ih =>
    rw [tail,sub_eq_add_neg]
    exact (v.neg.add ((ih.mul m v).neg)).mono (height_next s r H k)

end WilliamsSSE.Paper.Corner
end
