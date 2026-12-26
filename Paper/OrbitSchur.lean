import Paper.OrbitTest
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-! # One Schur complement step in the leading-minor criterion -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Orbit
open Finset
variable {l r : List ℂ} {a b : ℂ} {x y : Seq} {i j k n m d N R : ℕ}
  {A B C D K α : ℝ}

open Matrix
variable {c v u : Col k}
open Filter Topology
variable {T U X Y : Sq k}
open scoped ComplexOrder

theorem pos_of_det {I : Type} [Fintype I] [DecidableEq I] {Z : Matrix I I ℂ}
    (p : Z.PosSemidef) (h : 0 < Z.det) : Z.PosDef := by
  apply p.1.posDef_iff_eigenvalues_pos.mpr
  intro i
  apply lt_of_le_of_ne (p.eigenvalues_nonneg i)
  intro e
  apply h.ne'
  rw [p.1.det_eq_prod_eigenvalues]
  exact Finset.prod_eq_zero (mem_univ i) (by rw [← e];simp)

theorem positive_right (p : 0 < a) (q : 0 < a*b) : 0 < b := by
  rw [Complex.pos_iff] at p q ⊢
  rw [Complex.mul_re,Complex.mul_im,← p.2,zero_mul,zero_mul,sub_zero,add_zero] at q
  exact ⟨pos_of_mul_pos_right q.1 p.1.le,
    (mul_eq_zero.mp q.2.symm).resolve_left p.1.ne' |>.symm⟩

theorem one_psd (Z : Sq 1) (h : 0 < Z.det) : Z.PosSemidef := by
  have w : Z = diagonal (fun _ => Z 0 0) := by
    ext i j
    rw [Subsingleton.elim i 0,Subsingleton.elim j 0,diagonal_apply_eq]
  rw [det_fin_one] at h
  rw [w,posSemidef_diagonal_iff]
  exact fun _ => h.le

theorem border_positive {Z : Sq k} {B : Matrix (Fin k) (Fin 1) ℂ} {D : Sq 1}
    (p : Z.PosDef) (q : 0 < (fromBlocks Z B Bᴴ D).det) :
    (fromBlocks Z B Bᴴ D).PosDef := by
  let _ := p.isUnit.invertible
  apply pos_of_det _ q
  rw [PosDef.fromBlocks₁₁ _ _ p]
  rw [det_fromBlocks₁₁,invOf_eq_nonsing_inv] at q
  exact one_psd _ (positive_right p.det_pos q)

end WilliamsSSE.Paper.Orbit
end
