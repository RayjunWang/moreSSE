import Paper.FieldChosen

/-! # Existence and use of any choice of eigenvalue representatives -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.LatticeCharacter
open Module LinearMap Polynomial
variable {M H T K : Type} [AddCommGroup M] [Module ℚ M]
  [AddCommGroup H] [Module ℚ H] [AddCommGroup T] [Module ℚ T]
  {n k N : ℕ} {s : System M k} {b : System H k} {c : System T k}
  {f : M →ₗ[ℚ] H} {g : H →ₗ[ℚ] T} {S : Submodule ℚ M} {v : SG.Vector N}
variable {Ω ι : Type} [Field Ω] [CharZero Ω] {z : Ω} {A : End ℚ M} {a : ι → Ω}
variable [FiniteDimensional ℚ M]

theorem representatives_exist (Ω : Type) [Field Ω] [CharZero Ω] (A : End ℚ M) :
    ∃ (I : Type) (_ : Fintype I) (a : I → Ω), Representatives a A := by
  classical
  let Z : Set Ω := {z | Eigen A z}
  have h : Z.Finite := Module.End.finite_hasEigenvalue (A.baseChange Ω)
  let P := minpoly ℚ '' Z
  have l : P.Finite := h.image _
  let a : P → Ω := fun i => i.property.choose
  have w (i : P) : Eigen A (a i) ∧ minpoly ℚ (a i)=i.val := i.property.choose_spec
  refine ⟨P,l.fintype,a,fun i => (w i).1,?_⟩
  intro z e
  let i : P := ⟨minpoly ℚ z,⟨z,e,rfl⟩⟩
  refine ⟨i,(w i).2,?_⟩
  intro j q
  exact Subtype.ext ((w j).2.symm.trans q)

theorem determinant_formula [Fintype ι] [IsAlgClosed Ω]
    [Module.IsTorsionFree ℤ M] {D : Submodule ℤ M} (hn : 0<N)
    (p : Admits s D) (e : Function.Injective s.A) (r : Representatives a s.time) :
    Formula (r.list e (p.realizes N).time_integral) s (p.character N) :=
  p.formula hn (r.covers _ _) e

end WilliamsSSE.Paper.LatticeCharacter
end
