import Paper.SpectralPolynomial

/-! # Dividing the action on the lattice by the full common factor -/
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

theorem Divisible.scaled (h : Divisible q A) {x : Fin n → ℤ} (a : x ∈ lattice q A) :
    ∃ y ∈ lattice q A, A *ᵥ x = q • y := by
  induction a using Submodule.span_induction with
  | mem x e =>
    obtain ⟨j,b,y,rfl⟩ := e
    refine ⟨q^(n-(j+1)) • (A^(j+1) *ᵥ y),?_,?_⟩
    · by_cases v : j+1=n
      · rw [v,Nat.sub_self,pow_zero,one_smul]
        exact h.image y
      exact weighted q A (by omega) y
    rw [Matrix.mulVec_smul,Matrix.mulVec_mulVec,← pow_succ',smul_smul,
      ← pow_succ',show n-(j+1)+1=n-j by omega]
  | zero => exact ⟨0,Submodule.zero_mem _,by simp⟩
  | add u v _ _ a b =>
    obtain ⟨r,t,d⟩ := a
    obtain ⟨s,p,e⟩ := b
    exact ⟨_,Submodule.add_mem _ t p,by rw [Matrix.mulVec_add,d,e,smul_add]⟩
  | smul c v _ b =>
    obtain ⟨y,l,w⟩ := b
    exact ⟨_,Submodule.smul_mem _ c l,by rw [Matrix.mulVec_smul,w,smul_comm]⟩

end WilliamsSSE.Paper.Spectral
end
