import Paper.ChartInverse
import Paper.ChartRecovery

/-!
# The entrance and exit series and the exact first-return formula
-/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Cuts.FiniteChart
open Williams.Subdivision Matrix Finset
variable {I J K : Type} {u v a b i j n : ℕ}

variable [Fintype J] [DecidableEq J] {C : Matrix J J ℕ}
  {A : ℕ → Matrix I J ℕ} {B : ℕ → Matrix J I ℕ} {Q : ℕ → Matrix I I ℕ}

theorem entrance_series (A : ℕ → Matrix I J ℕ) (C : Matrix J J ℕ) :
    delayed (enter A C) = delayed A * resolvent C := by
  rw [enter,delayed,delayed,series_conv,inverse,Matrix.smul_mul]

theorem exit_series (B : ℕ → Matrix J I ℕ) (C : Matrix J J ℕ) :
    delayed (leave B C) = resolvent C * delayed B := by
  rw [leave,delayed,delayed,series_conv,inverse,Matrix.mul_smul]

theorem return_series (Q : ℕ → Matrix I I ℕ) (A : ℕ → Matrix I J ℕ)
    (B : ℕ → Matrix J I ℕ) (C : Matrix J J ℕ) :
    delayed (expand Q A B C).F = delayed Q + delayed A * resolvent C * delayed B := by
  change delayed (Q + shift (conv A (leave B C))) = _
  rw [delayed,series_add,smul_add,series_shift,delayed,series_conv,
    ← Matrix.smul_mul,← Matrix.mul_smul]
  change delayed Q + delayed A * delayed (leave B C) = _
  rw [exit_series,Matrix.mul_assoc]

theorem cut_exact {P : Chart I J} (h : Tails P u v) :
    delayed P.F = delayed (direct P u v) +
      delayed (atTime u (P.enter u)) * resolvent P.graph * delayed (atTime v (P.leave v)) := by
  have r := (recover_all h).1
  rw [← return_series]
  exact congrArg delayed r.symm

end WilliamsSSE.Paper.Cuts.FiniteChart
end
