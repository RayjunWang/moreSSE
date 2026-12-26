import Paper.RootCast

/-!
# Simplicity and strict dominance of the positive root
-/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.PeriodEstimate
open Matrix Polynomial
variable {I : Type} [Fintype I] [DecidableEq I]
  {M T P : Matrix I I ℂ} {z : ℂ} {x y : I → ℂ} {k n : ℕ}

open Filter Topology
variable {r : ℝ}

open Stationary Perron Signed Periods Streams Growth
variable {m d : ℕ} {A : Mat m m} {v w : Fin m → ℝ}

def tailMatrix (A : Mat m m) (r : ℝ) (v w : Fin m → ℝ) :=
  residual (complexA A) (vecMulVec (embed v) (embed w)) r

theorem roots (h : PerronPair A r v w) :
    ({0} : Multiset ℂ) + (complexA A).charpoly.roots =
      (tailMatrix A r v w).charpoly.roots + {(r : ℂ)} := by
  have hm : 0 < Fintype.card (Fin m) := by
    by_contra! a
    have : IsEmpty (Fin m) := Fintype.card_eq_zero_iff.mp (Nat.eq_zero_of_le_zero a)
    have d := h.mass
    simp [dotProduct] at d
  have g : ((r : ℂ) • embed v) ⬝ᵥ embed w = (r : ℂ) := by
    rw [smul_dotProduct,dotProduct_comm,embed_mass h,smul_eq_mul,mul_one]
  have q := (projection h).residual_right
  have a : tailMatrix A r v w * vecMulVec ((r : ℂ) • embed v) (embed w) = 0 := by
    rw [smul_vecMulVec]; exact q
  simpa only [tailMatrix,residual,smul_vecMulVec,sub_add_cancel] using roots_delete hm g a

theorem tail_spectrum (h : PerronPair A r v w) (a : z ∈ (tailMatrix A r v w).charpoly.roots) :
    ‖z‖ < r := by
  by_cases e : z = 0
  · rw [e,norm_zero]; exact h.rate
  exact ((projection h).root_gap a e).2

theorem simple (h : PerronPair A r v w) :
    rootMultiplicity (r : ℂ) (complexA A).charpoly = 1 := by
  classical
  have ne : (r : ℂ) ≠ 0 := by exact_mod_cast h.rate.ne'
  have u : (r : ℂ) ∉ (tailMatrix A r v w).charpoly.roots := by
    intro p
    have e := tail_spectrum h p
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos h.rate] at e
    exact (lt_irrefl _ e).elim
  have a := congrArg (Multiset.count (r : ℂ)) (roots h)
  rw [Multiset.count_add,Multiset.count_add,Multiset.count_eq_zero.mpr u,
    Multiset.count_eq_zero.mpr (by simpa only [Multiset.mem_singleton] using ne),
    zero_add,zero_add,Multiset.count_singleton_self,Polynomial.count_roots] at a
  exact a

theorem strict (h : PerronPair A r v w) (p : z ∈ (complexA A).charpoly.roots)
    (e : z ≠ (r : ℂ)) : ‖z‖ < r := by
  have u := Multiset.mem_add.mpr (Or.inr p :
      z ∈ ({0} : Multiset ℂ) ∨ z ∈ (complexA A).charpoly.roots)
  rw [roots h,Multiset.mem_add,Multiset.mem_singleton] at u
  exact tail_spectrum h (u.resolve_right e)

theorem bounded (h : PerronPair A r v w) (z : ℂ) (p : z ∈ (complexA A).charpoly.roots) :
    ‖z‖ ≤ r := by
  by_cases e : z = (r : ℂ)
  · rw [e,Complex.norm_real,Real.norm_eq_abs,abs_of_pos h.rate]
  exact (strict h p e).le

end WilliamsSSE.Paper.PeriodEstimate
end
