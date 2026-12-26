import Paper.SpectralBasis
import Paper.SpectralFlat

/-! # A signed shift equivalence with the matrix on the weighted lattice -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Spectral
open Williams WilliamsSSE.Bridge Polynomial Matrix Finset
open Williams.Restriction Williams.Restriction.Stable Williams.Congruence
open Williams.Congruence.Slots Williams.Restriction.Truncation
open Williams.Layer Layers _root_.WilliamsSSE.Paper.Dilation Dilation.Scalar
variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  {M T : Type} [AddCommGroup M] [Module Z M] [AddCommGroup T] [Module Z T]
  {k c p n m N l : ℕ} {P Q L D : Matrix I I Z} {e : I ↪ ℕ}
  {a b : I → M} {u v : I → T}
variable {A : Matrix (Fin n) (Fin n) ℤ} {q : ℤ} {i : ℕ}

theorem passes {D : Matrix (Fin n) (Fin m) ℤ} {B : Matrix (Fin m) (Fin m) ℤ}
    (w : A*D=D*B) (k : ℕ) : A^k * D = D * B^k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ,Matrix.mul_assoc,w,← Matrix.mul_assoc,ih,Matrix.mul_assoc,← pow_succ]

theorem Divisible.lag (h : Divisible q A) :
    ∃ (m : ℕ) (C : Matrix (Fin m) (Fin m) ℤ) (D : Matrix (Fin n) (Fin m) ℤ)
      (E : Matrix (Fin m) (Fin n) ℤ),
      A*D=D*(q • C) ∧ (q • C)*E=E*A ∧ D*E=A^n ∧ E*D=(q • C)^n := by
  obtain ⟨m,D,t,b⟩ := lattice_basis q A
  obtain ⟨E,a⟩ := last_level h b
  obtain ⟨C,d⟩ := coordinate h b
  refine ⟨m,C,D,E,d,left_cancel t ?_,a,left_cancel t ?_⟩
  · rw [← Matrix.mul_assoc,← d,Matrix.mul_assoc,a,← Matrix.mul_assoc,a,← pow_succ',pow_succ]
  rw [← Matrix.mul_assoc,a,passes d]

theorem vanishing (pp : Nat.Prime p) (u : p ≤ N)
    (h : Divisible ((p:ℤ)^(weight p N+1)) A) : Vanishes N p A := by
  obtain ⟨_,C,D,E,x,y,s,t⟩ := h.lag
  exact transport x y s t (multiples pp u C)

end WilliamsSSE.Paper.Spectral
end
