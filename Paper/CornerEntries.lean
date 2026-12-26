import Paper.CornerSignDen

/-! # Coordinate bounds give a small cleared matrix for the orbit test -/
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

theorem Entries.clear (w : Entries o φ γ) (a : Forms.Integral Λ.toAddSubgroup o)
    (m : x ∈ Λ) (h : limited o (2^β) x) :
    ∃ c : ℚ, 0<c ∧ ∃ X : Matrix J J ℤ, up X=c • φ x ∧
      ∀ i j, (X i j).natAbs ≤ 2^(s+(β+γ)) := by
  obtain ⟨c,v,U,t,l⟩ := w
  choose g r using a.2 x m
  let X := ∑ i, g i • U i
  refine ⟨c,v,X,?_,?_⟩
  · calc
      up X = ∑ i, c • (o.repr x i • φ (o i)) := by
        rw [show X=∑ i, g i • U i from rfl,map_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [map_zsmul,t,← Int.cast_smul_eq_zsmul ℚ,r,smul_comm]
      _ = _ := by
        have j := congrArg φ (o.sum_repr x)
        rw [map_sum] at j
        simp only [map_smul] at j
        rw [← Finset.smul_sum,j]
  intro i j
  have q (k : Fin s) : |up (U k) i j| ≤ ((2^γ:ℕ):ℚ) := by
    rw [up_apply,← Int.cast_abs,← Int.natCast_natAbs]
    exact_mod_cast l k i j
  have eq : ((X i j:ℤ):ℚ) = ∑ k, o.repr x k * up (U k) i j := by
    simp only [X,Matrix.sum_apply,Matrix.smul_apply]
    simp only [zsmul_eq_mul,Int.cast_sum,Int.cast_mul,Int.cast_id,r,up_apply]
  have u : ((X i j).natAbs:ℚ) ≤ ((s*(2^β*2^γ):ℕ):ℚ) := by
    rw [← Int.cast_natCast,Int.natCast_natAbs,Int.cast_abs,eq]
    exact dot h q
  have d : (X i j).natAbs ≤ s*(2^β*2^γ) := by exact_mod_cast u
  exact d.trans (by rw [pow_add,pow_add];exact Nat.mul_le_mul_right _ (Forms.count s))

theorem Entries.delay (w : Entries o φ γ) (a : Forms.Integral Λ.toAddSubgroup o)
    (t : ∀ i j, A i j ≤ 2^α) (p : Den Λ o k β x)
    (u : ∃ n, Rounding.Good (timeOf A) n (φ x)) :
    Rounding.Good (timeOf A) (Orbit.stop (Fintype.card J) α (s+(β+γ))) (φ x) := by
  obtain ⟨d,r,l,q⟩ := p.numerator
  obtain ⟨c,v,X,m,h⟩ := w.clear a l q
  rw [map_smul,smul_smul] at m
  exact clear_delay (mul_pos v r) m t h u

end WilliamsSSE.Paper.Corner
end
