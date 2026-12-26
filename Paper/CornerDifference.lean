import Paper.CornerFactors

/-! # Subtraction with one additional bit after cross multiplication -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Corner
open WilliamsSSE.Order Module
variable {E F : Type} [Ring E] [Ring F] {Λ : Subring E} {Ω : Subring F}
  {e f g x y z t : E} {n m k j h : ℕ} {π : E →+* F}
variable {O : Object Λ z e} {u v : Loop O} {I : Ideal E}
  {P : Subgroup (Loop O)}
variable [Algebra ℚ E] {s H B r L : ℕ} {o : Basis (Fin s) ℚ E}
variable {a b d ℓ α β γ : ℕ}

theorem Den.sub (p : Den Λ o a a x) (q : Den Λ o b b y) :
    Den Λ o (a+b+1) (a+b+1) (x-y) := by
  obtain ⟨i,hi,e,v,t⟩ := p
  obtain ⟨j,hj,f,w,l⟩ := q
  refine ⟨i*j,mul_ne_zero hi hj,?_,?_⟩
  · rw [Int.natAbs_mul]
    exact (Nat.mul_le_mul e f).trans (by rw [← pow_add];exact Nat.pow_le_pow_right (by decide) (by omega))
  have p : ((↑(i*j:ℤ)):ℚ) • (x-y)= (j:ℚ) • ((i:ℚ) • x) - (i:ℚ) • ((j:ℚ) • y) := by
    rw [Int.cast_mul,smul_sub,smul_smul,smul_smul,mul_comm (j:ℚ)]
  rw [p]
  refine ⟨Λ.sub_mem (scaled_mem v j) (scaled_mem w i),?_⟩
  have h : limited o (2^a*2^b) (-((i:ℚ) • ((j:ℚ) • y))) := by
    intro k
    rw [map_neg,Finsupp.neg_apply,abs_neg]
    exact l.scale e k
  rw [sub_eq_add_neg]
  exact ((t.scale f).add h).mono (by rw [pow_succ,pow_add,mul_comm (2^b),mul_two])

end WilliamsSSE.Paper.Corner
end
