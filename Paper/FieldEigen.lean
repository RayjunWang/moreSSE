import Paper.FieldCorrection
import Mathlib.LinearAlgebra.Charpoly.BaseChange
import Mathlib.LinearAlgebra.Eigenspace.Charpoly
import Mathlib.FieldTheory.IsAlgClosed.Basic

/-! # Eigenvalues in an algebraic closure and rational primary factors -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.LatticeCharacter
open Module LinearMap Polynomial
variable {M H T K : Type} [AddCommGroup M] [Module ℚ M]
  [AddCommGroup H] [Module ℚ H] [AddCommGroup T] [Module ℚ T]
  {n k N : ℕ} {s : System M k} {b : System H k} {c : System T k}
  {f : M →ₗ[ℚ] H} {g : H →ₗ[ℚ] T} {S : Submodule ℚ M} {v : SG.Vector N}
variable {Ω ι : Type} [Field Ω] [CharZero Ω] {z : Ω} {A : End ℚ M} {a : ι → Ω}

def Eigen (A : End ℚ M) (z : Ω) := Module.End.HasEigenvalue (A.baseChange Ω) z

theorem Eigen.zero (h : Eigen A z) : aeval z (minpoly ℚ A)=0 := by
  obtain ⟨x,p⟩ := Module.End.HasEigenvalue.exists_hasEigenvector h
  exact Primary.zero_of_eigen (A:=A) (α:=z)
    (sub_eq_zero.mpr (Module.End.mem_eigenspace_iff.mp p.1)) p.2

theorem Eigen.ne (h : Eigen A z) (e : Function.Injective A) : z≠0 := by
  obtain ⟨x,p⟩ := Module.End.HasEigenvalue.exists_hasEigenvector h
  intro t
  have g := Module.End.mem_eigenspace_iff.mp p.1
  rw [t,zero_smul] at g
  exact p.2 ((Primary.extend_inj Ω e) (g.trans (map_zero _).symm))

theorem Eigen.integral (h : Eigen A z) (p : IsIntegral ℤ A) : IsIntegral ℤ z := by
  refine ⟨minpoly ℤ A,minpoly.monic p,?_⟩
  change aeval z (minpoly ℤ A)=0
  rw [← aeval_map_algebraMap ℚ]
  obtain ⟨q,r⟩ := minpoly.dvd_map_of_isScalarTower ℤ ℚ A
  rw [r,map_mul,h.zero,zero_mul]

variable [FiniteDimensional ℚ M]

theorem eigen_of_zero (t : aeval z (minpoly ℚ A)=0) : Eigen A z := by
  rw [Eigen,Module.End.hasEigenvalue_iff_isRoot_charpoly,LinearMap.charpoly_baseChange,
    IsRoot,eval_map,← aeval_def]
  obtain ⟨q,w⟩ := LinearMap.minpoly_dvd_charpoly A
  rw [w,map_mul,t,zero_mul]

theorem eigen_of_factor [IsAlgClosed Ω] {p : ℚ[X]} (d : p.Monic)
    (e : Irreducible p) (h : p ∣ minpoly ℚ A) :
    ∃ z : Ω, Eigen A z ∧ minpoly ℚ z=p := by
  obtain ⟨x,g⟩ := IsAlgClosed.exists_aeval_eq_zero Ω p (degree_pos_of_irreducible e).ne'
  refine ⟨x,eigen_of_zero ?_,(minpoly.eq_of_irreducible_of_monic e g d).symm⟩
  obtain ⟨q,r⟩ := h
  rw [r,map_mul,g,zero_mul]

omit [FiniteDimensional ℚ M] in
theorem Delayed.time_integral (p : Delayed s N v) : IsIntegral ℤ s.time := by
  have : Module.IsTorsionFree ℤ M := rational_free _
  obtain ⟨_,_,e,_⟩ := p
  exact integral_lift e.integral.1 (fun _ => rfl)

end WilliamsSSE.Paper.LatticeCharacter
end
