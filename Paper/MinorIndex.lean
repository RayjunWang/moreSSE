import Paper.Diagonal
import Mathlib.LinearAlgebra.FreeModule.Finite.CardQuotient
import Mathlib.LinearAlgebra.Matrix.Nondegenerate

/-! # The gcd of maximal minors is the index of the projected lattice -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Minors
open Matrix
variable {r k : ℕ} {J : Type} [Fintype J]
  {Z : Matrix (Fin r) J ℤ} {w : Fin r → J} {d : ℕ}

def lattice (Z : Matrix (Fin r) J ℤ) := LinearMap.range Z.mulVecLin

theorem basis_index {C : Matrix (Fin r) (Fin r) ℤ} (u : basis Z C) :
    Nat.card ((Fin r → ℤ) ⧸ lattice Z) = C.det.natAbs := by
  have e : lattice Z = LinearMap.range C.toLin' := Submodule.ext fun x => u.2 x
  have a : Function.Injective C.toLin' := Matrix.mulVec_injective_of_det_ne_zero u.1
  rw [e,← LinearMap.det_toLin']
  exact (Submodule.natAbs_det_equiv _ (LinearEquiv.ofInjective C.toLin' a)).symm

omit [Fintype J] in
theorem rows_scalar (a : HasScalar Z w d) (h : k ≤ r) :
    HasScalar (rows Z h) (w ∘ Fin.castLE h) d := by
  intro x y
  rw [rows,submatrix_apply,Function.comp_apply,id_eq,a]
  by_cases e : x=y
  · subst y; simp
  have v : Fin.castLE h x ≠ Fin.castLE h y := fun t =>
    e (Fin.ext (congrArg (@Fin.val r) t))
  rw [if_neg v,if_neg e]

theorem rows_gcd (h : k ≤ r) : gcds (rows Z h) k = gcds Z k := by
  rw [gcds_eq le_rfl,gcds_eq h]
  have e : family (rows Z h) le_rfl = family Z h := by
    funext f
    have a : minor (rows Z h) le_rfl f = minor Z h f := by
      ext i j
      rfl
    exact congrArg Matrix.det a
  rw [e]

theorem prefix_index (u : HasScalar Z w d) (a : d ≠ 0) (h : k ≤ r) :
    Nat.card ((Fin k → ℤ) ⧸ lattice (rows Z h)) = (gcds Z k).natAbs := by
  have v := rows_scalar u h
  rw [← pow_one d] at v
  obtain ⟨t,_,e,_,p⟩ := build v a
  rw [basis_index e,p,rows_gcd]

end WilliamsSSE.Paper.Minors
end
