import Paper.PerronApproxMul

/-! # Uniform estimates for determinants and Cramer numerators -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.PerronTest
open Matrix Finset _root_.WilliamsSSE.Paper.Orbit
variable {I J : Type} [Fintype I] [Fintype J] {x : I → ℂ}
  {h D k n m e f a b d : ℕ} {z w : ℂ} {u v : ℤ}
variable [DecidableEq J] {Z : Matrix J J ℂ} {U : Matrix J J ℤ}

theorem Approx.det (a : 0 < h) (p : ∀ i j, Approx x h D (Z i j) (U i j) e m) :
    Approx x h D Z.det U.det (e*Fintype.card J) (detCost (Fintype.card I+2) (Fintype.card J) m) := by
  rw [Matrix.det_apply,Matrix.det_apply,detCost,← Fintype.card_perm]
  apply Approx.total a
  intro σ
  apply Approx.units
  rw [← card_univ]
  exact Approx.product a (fun i => p (σ i) i) _

theorem Approx.cramer (a : 0 < h) (p : ∀ i j, Approx x h D (Z i j) (U i j) e m)
    {b : J → ℂ} {c : J → ℤ} (q : ∀ i, Approx x h D (b i) (c i) e m) (i : J) :
    Approx x h D (Z.cramer b i) (U.cramer c i) (e*Fintype.card J)
      (detCost (Fintype.card I+2) (Fintype.card J) m) := by
  rw [Matrix.cramer_apply,Matrix.cramer_apply]
  apply Approx.det a
  intro v w
  by_cases f : w = i
  · subst w
    rw [updateCol_self,updateCol_self]
    exact q v
  rw [updateCol_ne f,updateCol_ne f]
  exact p v w

theorem Approx.int_size (p : Approx x h D z u e m) : u.natAbs ≤ m*h^e := by
  have s := p.approx_size
  have a := p.pos
  rw [decode,norm_div,norm_pow,Complex.norm_natCast,Complex.norm_intCast,
    div_le_iff₀ (by positivity)] at s
  rw [← Int.ofNat_le,Int.natCast_natAbs]
  exact_mod_cast s

end WilliamsSSE.Paper.PerronTest
end
