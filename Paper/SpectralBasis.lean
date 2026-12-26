import Paper.SpectralLattice

/-! # An integral coordinate map for the invariant lattice -/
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

theorem lattice_basis (q : ℤ) (A : Matrix (Fin n) (Fin n) ℤ) :
    ∃ (r : ℕ) (D : Matrix (Fin n) (Fin r) ℤ),
      Function.Injective D.mulVec ∧ ∀ x, x ∈ lattice q A ↔ ∃ y, D *ᵥ y = x := by
  let L := lattice q A
  let r := Module.finrank ℤ L
  let b : Module.Basis (Fin r) ℤ L := Module.finBasis ℤ L
  let D : Matrix (Fin n) (Fin r) ℤ := Matrix.of fun i j => (b j).val i
  have t (x : Fin r → ℤ) : D *ᵥ x = (b.equivFun.symm x).val := by
    rw [b.equivFun_symm_apply]
    change D *ᵥ x = L.subtype (∑ j, x j • b j)
    simp only [map_sum,map_smul]
    funext i
    simp [D,Matrix.mulVec,dotProduct,Finset.sum_apply,mul_comm]
  refine ⟨r,D,?_,fun x => ⟨?_,?_⟩⟩
  · intro u v e
    rw [t,t] at e
    exact b.equivFun.symm.injective (Subtype.ext e)
  · intro h
    refine ⟨b.equivFun ⟨x,h⟩,?_⟩
    rw [t,LinearEquiv.symm_apply_apply]
  rintro ⟨y,rfl⟩
  rw [t]
  exact (b.equivFun.symm y).property

variable {r : ℕ} {D : Matrix (Fin n) (Fin r) ℤ}

theorem left_cancel (t : Function.Injective D.mulVec) {X Y : Matrix (Fin r) (Fin m) ℤ}
    (e : D*X=D*Y) : X=Y := by
  ext i j
  have s : D *ᵥ X.col j = D *ᵥ Y.col j := funext fun k => congrFun (congrFun e k) j
  exact congrFun (t s) i

theorem last_level (h : Divisible q A)
    (b : ∀ x, x ∈ lattice q A ↔ ∃ y, D *ᵥ y = x) :
    ∃ E : Matrix (Fin r) (Fin n) ℤ, D*E=A^n := by
  have x (j : Fin n) : ∃ y, D *ᵥ y = (A^n).col j :=
    (b _).mp (by rw [← Matrix.mulVec_single_one]; exact h.image _)
  choose y t using x
  exact ⟨Matrix.of fun i j => y j i,Matrix.ext fun i j => congrFun (t j) i⟩

theorem coordinate (h : Divisible q A)
    (b : ∀ x, x ∈ lattice q A ↔ ∃ y, D *ᵥ y = x) :
    ∃ C : Matrix (Fin r) (Fin r) ℤ, A*D=D*(q • C) := by
  have x (j : Fin r) : ∃ y, A *ᵥ D.col j = q • (D *ᵥ y) := by
    have t : D.col j ∈ lattice q A := (b _).mpr ⟨_,Matrix.mulVec_single_one D j⟩
    obtain ⟨v,u,e⟩ := h.scaled t
    obtain ⟨w,rfl⟩ := (b v).mp u
    exact ⟨_,e⟩
  choose y t using x
  refine ⟨Matrix.of fun i j => y j i,?_⟩
  rw [Matrix.mul_smul]
  exact Matrix.ext fun i j => congrFun (t j) i

end WilliamsSSE.Paper.Spectral
end
