import Paper.RootGap

/-!
# Printing the spectral estimate using only eigenvalues of the input matrix
-/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.PeriodEstimate
open Matrix Polynomial
variable {I : Type} [Fintype I] [DecidableEq I]
  {M T P : Matrix I I ℂ} {z : ℂ} {x y : I → ℂ} {k n : ℕ}

open Filter Topology
variable {r : ℝ}

structure Dominant (M P : Matrix I I ℂ) (r : ℝ) : Prop where
  rate : 0 < r
  idem : P * P = P
  mass : P.trace = 1
  left : P * M = (r : ℂ) • P
  right : M * P = (r : ℂ) • P
  limit : ∀ i j, Tendsto (fun k : ℕ => (r : ℂ)⁻¹^k * (M^k) i j) atTop (𝓝 (P i j))

def residual (M P : Matrix I I ℂ) (r : ℝ) := M - (r : ℂ) • P

namespace Dominant
variable (b : Dominant M P r)
include b

theorem residual_left : P * residual M P r = 0 := by
  rw [residual,mul_sub,b.left,Matrix.mul_smul,b.idem,sub_self]

theorem residual_right : residual M P r * ((r : ℂ) • P) = 0 := by
  rw [residual,Matrix.mul_smul,sub_mul,b.right,Matrix.smul_mul,b.idem,sub_self,smul_zero]

theorem root_gap (a : z ∈ (residual M P r).charpoly.roots) (nz : z ≠ 0) :
    z ∈ M.charpoly.roots ∧ ‖z‖ < r := by
  obtain ⟨p,x,hx,g,v⟩ := residual_root b.residual_left
    (sub_add_cancel M ((r : ℂ) • P)).symm a nz
  exact ⟨p,gap b.rate b.limit g v hx⟩

theorem root_bound {s : ℝ} (hs : 0 ≤ s)
    (h : ∀ z ∈ M.charpoly.roots, z ≠ (r : ℂ) → ‖z‖ ≤ s)
    (z : ℂ) (a : z ∈ (residual M P r).charpoly.roots) : ‖z‖ ≤ s := by
  by_cases t : z = 0
  · rwa [t,norm_zero]
  obtain ⟨p,g⟩ := b.root_gap a t
  apply h z p
  rintro rfl
  rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos b.rate] at g
  exact (lt_irrefl _ g).elim

theorem trace_split (hk : 0 < k) :
    trace (M^k) = trace ((residual M P r)^k) + (r : ℂ)^k := by
  have p : ((r : ℂ) • P) * ((r : ℂ) • P) = (r : ℂ) • ((r : ℂ) • P) := by
    rw [Matrix.smul_mul,Matrix.mul_smul,b.idem]
  have q : trace ((r : ℂ) • P) = (r : ℂ) := by rw [trace_smul,b.mass,smul_eq_mul,mul_one]
  simpa only [residual,sub_add_cancel] using trace_delete b.residual_right p q hk

theorem trace_error (hk : 0 < k) {s : ℝ} (hs : 0 ≤ s)
    (h : ∀ z ∈ M.charpoly.roots, z ≠ (r : ℂ) → ‖z‖ ≤ s) :
    ‖trace (M^k) - (r : ℂ)^k‖ ≤ Fintype.card I * s^k := by
  rw [b.trace_split hk,add_sub_cancel_right]
  exact trace_bound (b.root_bound hs h) hk

end Dominant

end WilliamsSSE.Paper.PeriodEstimate
end
