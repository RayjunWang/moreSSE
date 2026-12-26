import Paper.RootProjection
import Paper.PerronNormalized

/-!
# The positive Perron projection over the complex numbers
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

def complexA (A : Mat m m) := A.map (Nat.castRingHom ℂ)

def embed (x : Fin m → ℝ) (i : Fin m) : ℂ := x i

theorem trace_cast (A : Mat m m) (k : ℕ) :
    trace ((complexA A)^k) = (↑(trace (A^k)) : ℂ) := by
  rw [complexA,← Matrix.map_pow]
  simp [trace,diag_apply]

theorem embed_right (h : PerronPair A r v w) :
    complexA A *ᵥ embed v = (r : ℂ) • embed v := by
  funext i
  have a := congrArg Complex.ofReal (congrFun h.right i)
  simpa [complexA,realM,embed,mulVec,dotProduct] using a

theorem embed_left (h : PerronPair A r v w) :
    embed w ᵥ* complexA A = (r : ℂ) • embed w := by
  funext i
  have a := congrArg Complex.ofReal (congrFun h.left i)
  simpa [complexA,realM,embed,vecMul,dotProduct] using a

theorem embed_mass (h : PerronPair A r v w) : embed w ⬝ᵥ embed v = 1 := by
  simpa [dotProduct,embed] using congrArg Complex.ofReal h.mass

theorem embed_limit (h : PerronPair A r v w) (i j : Fin m) : Tendsto
    (fun k : ℕ => (r : ℂ)⁻¹^k * ((complexA A)^k) i j) atTop
    (𝓝 ((vecMulVec (embed v) (embed w)) i j)) := by
  have e := (h.limit i j).ofReal
  simp only [realM_pow] at e
  simp only [complexA,← Matrix.map_pow]
  simpa [realM,embed,vecMulVec] using e

theorem projection (h : PerronPair A r v w) :
    Dominant (complexA A) (vecMulVec (embed v) (embed w)) r := by
  refine ⟨h.rate,?_,?_,?_,?_,embed_limit h⟩
  · rw [vecMulVec_mul_vecMulVec,embed_mass h,one_smul]
  · rw [trace_vecMulVec,dotProduct_comm,embed_mass h]
  · rw [vecMulVec_mul,embed_left h,vecMulVec_smul]
  · rw [mul_vecMulVec,embed_right h,smul_vecMulVec]

end WilliamsSSE.Paper.PeriodEstimate
end
