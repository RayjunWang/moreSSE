import Paper.CornerShort
import Paper.OrbitPolynomial

/-! # Orbit bounds after clearing a rational matrix by a positive scalar -/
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

abbrev timeOf (A : Matrix J J ℕ) := up (ints A)

theorem positive_time (A : Matrix J J ℕ) : ∀ i j, 0 ≤ timeOf A i j := by
  intro i j;rw [timeOf,up_apply];exact Int.cast_nonneg (good_ints A i j)

theorem good_scale {X : Matrix J J ℚ} {c : ℚ} (p : 0<c) :
    Rounding.Good (timeOf A) k (c • X) ↔ Rounding.Good (timeOf A) k X := by
  simp only [Rounding.Good,Matrix.mul_smul,Matrix.smul_apply,smul_eq_mul,
    mul_nonneg_iff_of_pos_left p]

theorem integral_good {X : Matrix J J ℤ} :
    Rounding.Good (timeOf A) k (up X) ↔ Good ((ints A)^k*X) := by
  simp only [Rounding.Good,Good,timeOf,← map_pow,← map_mul,up_apply,Int.cast_nonneg_iff]

theorem clear_delay {c : ℚ} {X : Matrix J J ℤ} {Y : Matrix J J ℚ}
    (p : 0<c) (q : up X=c • Y)
    (a : ∀ i j, A i j ≤ 2^α) (b : ∀ i j, (X i j).natAbs ≤ 2^β)
    (t : ∃ k, Rounding.Good (timeOf A) k Y) :
    Rounding.Good (timeOf A) (Orbit.stop (Fintype.card J) α β) Y := by
  obtain ⟨k,v⟩ := t
  rw [← good_scale p,← q,integral_good] at v ⊢
  intro i j
  have h : Orbit.Input A (X.col j) α β := ⟨a,fun i => b i j⟩
  exact h.deadline ⟨k,fun i => v i j⟩ i

end WilliamsSSE.Paper.Corner
end
