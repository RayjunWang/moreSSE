import Paper.OrbitRead
import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-! # A single quotient of bordered Hankel determinants for a finite limit -/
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
variable {f : ℕ → ℝ}

def widen (x : Seq) (k : ℕ) (u : Seq) : Matrix (Fin k ⊕ Fin 1) (Fin k ⊕ Fin 1) ℂ :=
  fromBlocks (hankel x k) (of fun i _ => x (k+i.val))
    (of fun _ j => u j.val) (of fun _ _ => u k)

theorem Least.border_det (p : Least x c) (u : Seq) :
    (widen x k u).det = (hankel x k).det * (u k - ∑ j : Fin k, u j.val * c j) := by
  let A := hankel x k
  let Y : Matrix (Fin k) (Fin 1) ℂ := of fun i _ => x (k+i.val)
  have au : IsUnit A := mulVec_injective_iff_isUnit.mp p.injective
  let _ := au.invertible
  have j (i : Fin k) : (A⁻¹ * Y) i 0 = c i := congrFun p.fit_eq i
  change (fromBlocks A Y (of fun _ j => u j.val) (of fun _ _ => u k)).det = _
  rw [det_fromBlocks₁₁,invOf_eq_nonsing_inv,Matrix.mul_assoc,det_fin_one,Matrix.sub_apply,
    Matrix.mul_apply]
  simp only [of_apply,j]
  rfl

def numerator (f : ℕ → ℝ) (k : ℕ) := (widen (diff f) k (complexify f)).det
def divider (f : ℕ → ℝ) (k : ℕ) := (widen (diff f) k (fun _ => 1)).det

theorem Least.limit_quotient (p : Least (diff f) c) :
    value f c = numerator f k / divider f k := by
  rw [numerator,divider,p.border_det,p.border_det,mul_div_mul_left _ _ p.det]
  simp only [value,corrected,combo,total,zero_add,one_mul]

end WilliamsSSE.Paper.Orbit
end
