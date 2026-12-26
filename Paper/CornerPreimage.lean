import Paper.CornerDifference

/-! # Lifting a bounded fraction by an integral section of the quotient -/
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
variable [Algebra ℚ F] {s₀ T t₀ δ : ℕ} {o' : Basis (Fin s₀) ℚ F} {X : F}

def SectionSize (Λ : Subring E) (o : Basis (Fin s) ℚ E) (o' : Basis (Fin s₀) ℚ F)
    (π : E →+* F) (T : ℕ) := ∀ i, ∃ x ∈ Λ, π x=o' i ∧ limited o T x

theorem preimage (p : SectionSize Λ o o' π T) (a : Forms.Integral Ω.toAddSubgroup o')
    (m : X ∈ Ω) (h : limited o' H X) :
    ∃ x ∈ Λ, π x=X ∧ limited o (s₀*(H*T)) x := by
  choose y v q l using p
  refine ⟨∑ i, o'.repr X i • y i,Λ.sum_mem ?_,?_,?_⟩
  · intro i _
    obtain ⟨k,t⟩ := a.2 X m i
    rw [t];exact scaled_mem (v i) k
  · simp only [map_sum,map_rat_smul,q]
    exact o'.sum_repr X
  intro i
  have e : o.repr (∑ j, o'.repr X j • y j) i = ∑ j, o'.repr X j * o.repr (y j) i := by
    simp only [map_sum,map_smul,Finsupp.finsetSum_apply,Finsupp.smul_apply,smul_eq_mul]
  rw [e]
  exact dot h (fun j => l j i)

theorem preimage_den (p : SectionSize Λ o o' π T) (a : Forms.Integral Ω.toAddSubgroup o')
    (u : Forms.Fits T δ) (w : Den Ω o' ℓ ℓ X) :
    ∃ x, π x=X ∧ Den Λ o (s₀+(ℓ+δ)) (s₀+(ℓ+δ)) x := by
  obtain ⟨j,nz,b,m,h⟩ := w
  obtain ⟨y,v,q,l⟩ := preimage p a m h
  have n : (j:ℚ) ≠ 0 := by exact_mod_cast nz
  refine ⟨(j:ℚ)⁻¹ • y,by rw [map_rat_smul,q,inv_smul_smul₀ n],j,nz,?_,?_⟩
  · exact b.trans (Nat.pow_le_pow_right (by decide) (by omega))
  rw [smul_inv_smul₀ n]
  exact ⟨v,l.mono ((Forms.count s₀).mul ((show Forms.Fits (2^ℓ) ℓ from le_rfl).mul u))⟩

end WilliamsSSE.Paper.Corner
end
