import Paper.ImageSize

/-! # Translating an integral basis back to an integer rectangle -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.ImageBasis
open Matrix Module WilliamsSSE.Lattice WilliamsSSE.Paper.Prescription
open WilliamsSSE.Paper.Pivot (Z Small)
variable {m n k a b r t d l : ℕ} {J : Type} [Fintype J] [DecidableEq J]
    {M : Matrix (Fin m) J ℤ} {C : Z m k}

structure Base (M : Matrix (Fin m) J ℤ) (C : Z m k) : Prop where
  independent : Function.Injective C.mulVec
  covers : ∀ y, (∃ z, M *ᵥ z = y) ↔ ∃ u, C *ᵥ u = y

variable {c : Basis (Fin k) ℚ (space M)}

def Presents (c : Basis (Fin k) ℚ (space M)) (C : Z m k) : Prop :=
  ∀ j, rat (C.col j) = (c j).val

omit [Fintype J] [DecidableEq J] in
theorem Presents.eval (h : Presents c C) (u : Fin k → ℤ) :
    rat (C *ᵥ u) = (c.equivFun.symm (rat u)).val := by
  rw [rat_mul,Basis.equivFun_symm_apply]
  unfold Presents at h
  simp only [Submodule.coe_sum,Submodule.coe_smul,h,rat]

omit [Fintype J] [DecidableEq J] in
theorem Presents.independent (h : Presents c C) : Function.Injective C.mulVec := by
  intro x y e
  apply rat_inj
  apply c.equivFun.symm.injective
  apply Subtype.ext
  rw [← h.eval,← h.eval,e]

omit [DecidableEq J] in
theorem Presents.generates (h : Presents c C) (w : Forms.Integral (lattice M) c) :
    Base M C := by
  refine ⟨h.independent,fun y => ?_⟩
  constructor
  · rintro ⟨x,rfl⟩
    let u : space M := ⟨_,sum_member M x⟩
    choose f e using w.2 u (show u ∈ lattice M from ⟨x,rfl⟩)
    have ef : c.equivFun u = rat f := funext e
    refine ⟨f,rat_inj ?_⟩
    rw [h.eval,← ef,c.equivFun.symm_apply_apply]
  rintro ⟨z,rfl⟩
  have s : c.equivFun.symm (rat z) ∈ lattice M := by
    rw [Basis.equivFun_symm_apply]
    apply (lattice M).sum_mem
    intro j _
    simpa only [rat,Int.cast_smul_eq_zsmul] using (lattice M).zsmul_mem (w.1 j) (z j)
  obtain ⟨v,hv⟩ := s
  exact ⟨v,rat_inj (hv.trans (h.eval _).symm)⟩

end WilliamsSSE.Paper.ImageBasis
end
