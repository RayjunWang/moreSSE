import Paper.ImageLayer

/-! # Inclusion and time between successive layers -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.ImageBasis
open Matrix Module WilliamsSSE.Lattice WilliamsSSE.Paper.Prescription
open WilliamsSSE.Paper.Pivot (Z Small)
variable {m n k a b r t d l : ℕ} {J : Type} [Fintype J] [DecidableEq J]
    {M : Matrix (Fin m) J ℤ} {C : Z m k}
variable {F : Z m m} {G : Z n n} {X : Z m n} {i j : ℕ}

variable {D : Z m r}

theorem Layer.inclusion (u : Layer F X i C) (v : Layer F X (i+1) D) :
    ∃ R, C*R = D := by
  apply (Minors.columns C D).mp
  intro j
  obtain ⟨x,z,h⟩ := (v.image _).mp ⟨Pi.single j 1,mulVec_single_one D j⟩
  refine (u.image _).mpr ⟨x,F *ᵥ z,?_⟩
  rw [mulVec_mulVec,← pow_succ,h]

theorem Layer.move (u : Layer F X i C) (v : Layer F X (i+1) D) (e : F*X=X*G) :
    ∃ S, D*S = F*C := by
  apply (Minors.columns D (F*C)).mp
  intro j
  obtain ⟨x,z,h⟩ := (u.image _).mp ⟨Pi.single j 1,mulVec_single_one C j⟩
  refine (v.image _).mpr ⟨G *ᵥ x,z,?_⟩
  change _ = F *ᵥ C.col j
  rw [← h,mulVec_add,mulVec_mulVec,mulVec_mulVec,mulVec_mulVec,e,← pow_succ']

theorem Layer.factor (u : Layer F X i C) : ∃ E, C*E=X := by
  apply (Minors.columns C X).mp
  intro j
  exact (u.image _).mpr ⟨Pi.single j 1,0,by simp⟩

theorem Layer.last {V : Z n m} (u : Layer F X l C) (q : X*V=F^l) : ∃ S, X*S=C := by
  apply (Minors.columns X C).mp
  intro j
  obtain ⟨x,z,h⟩ := (u.image _).mp ⟨Pi.single j 1,mulVec_single_one C j⟩
  exact ⟨x+V *ᵥ z,by rw [mulVec_add,mulVec_mulVec,q,h]⟩

end WilliamsSSE.Paper.ImageBasis
end
