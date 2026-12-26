import Paper.StableFiltered

/-! # Cancelling ambient time on the projected range -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.StableOrder
open Module WilliamsSSE.Order
variable {E F : Type} [Ring E] [Ring F] {Λ : Subring E}
  {P Q t u x y : E} {m n k j q : ℕ}

structure RangeAt (x P : E) (n : ℕ) : Prop where
  comm : Commute x P
  fixed : P*x^n=x^n
  part : ∃ u, P=u*x^n

theorem RangeAt.left (p : RangeAt x P n) {a b : E} (h : x^n*a=x^n*b) : P*a=P*b := by
  obtain ⟨u,q⟩ := p.part
  rw [q,mul_assoc,h,mul_assoc]

theorem RangeAt.cancel (p : RangeAt x P (n+1)) {a b : E} (l : P*a=a) (r : P*b=b)
    (q : x*a=x*b) : a=b := by
  rw [← l,← r]
  apply p.left
  rw [pow_succ,mul_assoc,q,mul_assoc]

theorem RangeAt.right (p : RangeAt x P n) : x^n*P=x^n := ((p.comm.pow_left n).eq).trans p.fixed

theorem RangeAt.idem (p : RangeAt x P n) : P*P=P := by
  obtain ⟨u,h⟩ := p.part
  conv_lhs => lhs;rw [h]
  rw [mul_assoc,p.right,← h]

open WilliamsSSE.Filtered Williams.PositiveDelay
variable {J Z : Type} [Fintype J] [DecidableEq J] [PartialOrder Z]
  {A : Matrix J J ℤ} {l : J → Z} {h : Allowed l l (A^q)} {Q₀ : algebra A l}

theorem Projection.matrix (p : Projection (period h) Q₀ (length J)) (w : 0<q) :
    RangeAt (up A) Q₀.val (length J) := by
  refine ⟨Q₀.property.1,p.support,?_⟩
  obtain ⟨y,i⟩ := p.range
  rw [((p.time y).pow_left _).eq] at i
  have u : length J ≤ q*length J := Nat.le_mul_of_pos_left _ w
  refine ⟨y.val*up A^(q*length J-length J),?_⟩
  rw [i,Subalgebra.coe_mul,Subalgebra.coe_pow,period_val,mul_assoc,← pow_add,
    Nat.sub_add_cancel u,pow_mul]

end WilliamsSSE.Paper.StableOrder
end
