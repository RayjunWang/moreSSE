import Paper.PhaseDescend

/-! # Recording the signs of nonzero real characters -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.PhaseColor
open WilliamsSSE.Order Corner
variable {E F P : Type} [Ring E] [Ring F] {Λ : Subring E} {Ω : Subring F}
  {e f x y z : E} {π : E →+* F} {h : ℕ} {μ : E → ℝ}

def bit (x : ℝ) : ZMod 2 := if 0<x then 0 else 1

theorem bit_zero (x : ℝ) : bit x=0 ↔ 0<x := by simp [bit]

theorem bit_mul {u v : ℝ} (a : u ≠ 0) (b : v ≠ 0) : bit (u*v)=bit v+bit u := by
  rcases lt_or_gt_of_ne a with a|a <;> rcases lt_or_gt_of_ne b with b|b
  · simp only [bit,if_pos (mul_pos_of_neg_of_neg a b),if_neg (not_lt_of_ge a.le),
      if_neg (not_lt_of_ge b.le)]
    decide
  · simp [bit,not_lt_of_ge (mul_neg_of_neg_of_pos a b).le,b,a.le]
  · simp [bit,not_lt_of_ge (mul_neg_of_pos_of_neg a b).le,a,b.le]
  · simp [bit,mul_pos a b,a,b]

def vector (μ : P → E → ℝ) (x : E) (p : P) := bit (μ p x)

variable {w : P → E → ℝ}

theorem signs (a : ∀ i, MultiplicativeOn e (w i)) (p q : Fraction e e) :
    vector w (q.forward*p.forward)=vector w p.forward+vector w q.forward := by
  funext i
  change bit _=bit _+bit _
  rw [(a i).mul q.src p.src]
  exact bit_mul (left_ne_zero_of_mul_eq_one ((a i).inverse q))
    (left_ne_zero_of_mul_eq_one ((a i).inverse p))

theorem colors (a : ∀ i, MultiplicativeOn e (w i)) (p : Fraction e f) :
    Colors e f (vector w) (fun x => vector w (x*p.back)) := by
  refine ⟨?_,signs a,?_⟩
  · intro x
    funext i
    exact (show ∀ a : ZMod 2, a+a=0 by decide) (x i)
  · intro v q
    rw [mul_assoc]
    exact signs a (v.paste p.flip) q

end WilliamsSSE.Paper.PhaseColor
end
