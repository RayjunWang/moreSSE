import Paper.CornerDelay

/-! # A positive denominator leaves the bound on absolute coordinates unchanged -/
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
open Williams.PositiveDelay WilliamsSSE.Filtered
variable {J : Type} [Fintype J] [DecidableEq J] {A : Matrix J J ℕ}
  {φ : E →ₗ[ℚ] Matrix J J ℚ} {M K R : ℕ}

theorem Den.numerator (p : Den Λ o a b x) :
    ∃ m : ℚ, 0 < m ∧ m • x ∈ Λ ∧ limited o (2^b) (m • x) := by
  obtain ⟨i,h,_,l,t⟩ := p
  rcases lt_or_gt_of_ne h with q|q
  · refine ⟨-(i:ℚ),neg_pos.mpr (by exact_mod_cast q),?_,?_⟩
    · rw [neg_smul];exact Λ.neg_mem l
    intro j
    rw [neg_smul,map_neg,Finsupp.neg_apply,abs_neg]
    exact t j
  exact ⟨i,by exact_mod_cast q,l,t⟩

def Entries (o : Basis (Fin s) ℚ E) (φ : E →ₗ[ℚ] Matrix J J ℚ) (b : ℕ) :=
  ∃ c : ℚ, 0<c ∧ ∃ U : Fin s → Matrix J J ℤ, (∀ i, up (U i)=c • φ (o i)) ∧
    ∀ i j k, (U i j k).natAbs ≤ 2^b

end WilliamsSSE.Paper.Corner
end
