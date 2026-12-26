import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.LinearAlgebra.Eigenspace.Charpoly
import Mathlib.Algebra.Polynomial.Reverse

/-! # All complex roots, including multiplicities -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Orbit
open Matrix Finset
variable {I J L : Type} [Fintype I] [Fintype J] [Fintype L]
  {d k m n r i j : ℕ} {a b z : ℂ}
  {V W : Matrix I I ℂ} {M P : Matrix I I ℤ}
  {x y : I → ℂ} {u v : J → ℂ}
open Polynomial
variable [DecidableEq I]

def eigenlist (V : Matrix I I ℂ) := V.charpoly.roots.toList

def factors (l : List ℂ) := (l.map (fun z => X - C z)).prod

theorem factorization (V : Matrix I I ℂ) : factors (eigenlist V) = V.charpoly := by
  rw [factors,eigenlist,← Multiset.prod_coe,← Multiset.map_coe,Multiset.coe_toList]
  exact ((IsAlgClosed.splits _).eq_prod_roots_of_monic V.charpoly_monic).symm

theorem degree (V : Matrix I I ℂ) : (eigenlist V).length = Fintype.card I := by
  rw [eigenlist,Multiset.length_toList,← (IsAlgClosed.splits _).natDegree_eq_card_roots,
    charpoly_natDegree_eq_dim]

theorem root_iff : a ∈ eigenlist V ↔ ∃ x : I → ℂ, x ≠ 0 ∧ V *ᵥ x = a • x := by
  rw [eigenlist,Multiset.mem_toList,mem_roots V.charpoly_monic.ne_zero,← charpoly_toLin',
    ← Module.End.hasEigenvalue_iff_isRoot_charpoly]
  constructor
  · intro p
    obtain ⟨x,q⟩ := p.exists_hasEigenvector
    exact ⟨x,q.2,q.apply_eq_smul⟩
  rintro ⟨x,h,w⟩
  exact Module.End.hasEigenvalue_of_hasEigenvector (x:=x)
    ⟨Module.End.mem_eigenspace_iff.mpr w,h⟩

omit [DecidableEq I] in
theorem top_index (p : x ≠ 0) : ∃ i, 0 < ‖x i‖ ∧ ∀ j, ‖x j‖ ≤ ‖x i‖ := by
  obtain ⟨j,h⟩ := Function.ne_iff.mp p
  obtain ⟨i,_,t⟩ := exists_max_image univ (fun k => ‖x k‖) ⟨j,mem_univ _⟩
  exact ⟨i,(norm_pos_iff.mpr h).trans_le (t _ (mem_univ j)),fun k => t k (mem_univ _)⟩

omit [DecidableEq I] in
theorem spectral_upper (p : x ≠ 0) (q : V *ᵥ x = a • x)
    (w : ∀ i j, ‖V i j‖ ≤ m) : ‖a‖ ≤ (Fintype.card I : ℝ)*m := by
  obtain ⟨i,h,t⟩ := top_index p
  have g : (V *ᵥ x) i = a*x i := congrFun q i
  apply le_of_mul_le_mul_right _ h
  rw [← norm_mul,← g,mulVec,dotProduct,mul_assoc]
  refine (norm_sum_le _ _).trans ?_
  have b := sum_le_sum (s:=univ) (fun j _ =>
    (norm_mul (V i j) (x j)).le.trans
    (mul_le_mul (w i j) (t j) (norm_nonneg _) (by positivity)))
  simpa only [sum_const,card_univ,nsmul_eq_mul] using b

end WilliamsSSE.Paper.Orbit
end
