import Paper.ThetaScale

/-! # A weighted integral lattice from the reciprocal characteristic polynomial -/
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

def Divisible (q : ℤ) (A : Matrix (Fin n) (Fin n) ℤ) : Prop :=
  ∀ i : ℕ, 0 < i → q^i ∣ A.charpolyRev.coeff i

theorem Divisible.coeff (h : Divisible q A) (t : i < n) :
    q^(n-i) ∣ A.charpoly.coeff i := by
  have b := h (n-i) (by omega)
  rw [← Matrix.reverse_charpoly,Polynomial.coeff_reverse,Matrix.charpoly_natDegree_eq_dim,
    Fintype.card_fin,revAt_le (by omega),Nat.sub_sub_self t.le] at b
  exact b

theorem cayley (A : Matrix (Fin n) (Fin n) ℤ) :
    A^n = -∑ i ∈ range n, A.charpoly.coeff i • A^i := by
  have z := A.aeval_self_charpoly
  have d : A.charpoly.natDegree=n := by simp
  have a := A.charpoly_monic.coeff_natDegree
  rw [d] at a
  rw [Polynomial.aeval_eq_sum_range,d,Finset.sum_range_succ,a,one_smul] at z
  exact eq_neg_of_add_eq_zero_right z

def generatorsFor (q : ℤ) (A : Matrix (Fin n) (Fin n) ℤ) : Set (Fin n → ℤ) :=
  {x | ∃ i : ℕ, i < n ∧ ∃ y : Fin n → ℤ, (q^(n-i)) • (A^i *ᵥ y) = x}

def lattice (q : ℤ) (A : Matrix (Fin n) (Fin n) ℤ) : Submodule ℤ (Fin n → ℤ) :=
  Submodule.span ℤ (generatorsFor q A)

theorem weighted (q : ℤ) (A : Matrix (Fin n) (Fin n) ℤ)
    (h : i < n) (y : Fin n → ℤ) :
    (q^(n-i)) • (A^i *ᵥ y) ∈ lattice q A :=
  Submodule.subset_span (s:=generatorsFor q A) ⟨i,h,y,rfl⟩

theorem Divisible.image (h : Divisible q A) (x : Fin n → ℤ) :
    A^n *ᵥ x ∈ lattice q A := by
  rw [cayley,Matrix.neg_mulVec,Matrix.sum_mulVec]
  apply Submodule.neg_mem
  apply Submodule.sum_mem
  intro i t
  obtain ⟨b,a⟩ := h.coeff (mem_range.mp t)
  rw [Matrix.smul_mulVec,a,mul_comm,mul_smul]
  exact Submodule.smul_mem _ _ (weighted q A (mem_range.mp t) x)

end WilliamsSSE.Paper.Spectral
end
