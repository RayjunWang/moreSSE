import Paper.TimeWitnessLag
import Paper.DelayShear

/-! # Exact total data size for the two extremal shears -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Fast.Witness
open Williams.PositiveDelay Matrix
open ShortLag (digits)
open Machine.Binary
variable {m n k l a b t r d : ℕ}

open Words.Delay.Shear

def shear (z : ℤ) : Triple := ⟨⟨2,U⟩,⟨2,U⟩,S z⟩

theorem shear_size (z : ℤ) : tripleSize (shear z) = digits z.natAbs + 15 := by
  have s : ShortLag.size ⟨2,U⟩ = 6 := by
    simp only [ShortLag.size,Fin.sum_univ_two]
    rfl
  change ShortLag.size ⟨2,U⟩ + ShortLag.size ⟨2,U⟩ + matrixSize (S z) = _
  rw [s]
  simp [matrixSize,vectorSize,S,Fin.sum_univ_two,digits]
  omega

theorem shear_delays (h : ℕ) :
    IsLeast {a | ∃ k, 0 < k ∧ PosLag.At U U (S (-(h:ℤ))) a k} h := by
  constructor
  · exact ⟨1,Nat.one_pos,(exact_range ..).mpr (by omega)⟩
  · rintro a ⟨k,_,e⟩
    have b := (exact_range ..).mp e
    omega

theorem shear_lags (h : ℕ) (p : 0 < h) :
    IsLeast {k | 0 < k ∧ ∃ a, PosLag.At U U (S (h:ℤ)) a k} h := by
  constructor
  · exact ⟨p,0,(exact_range ..).mpr (by omega)⟩
  · rintro k ⟨_,a,e⟩
    have b := (exact_range ..).mp e
    omega

theorem exponential (t : ℕ) :
    let H : ℕ := 2^t
    tripleSize (shear (-(H:ℤ))) = t+16 ∧ tripleSize (shear (H:ℤ)) = t+16 ∧
    IsLeast {a | ∃ k, 0 < k ∧ PosLag.At U U (S (-(H:ℤ))) a k} H ∧
    IsLeast {k | 0 < k ∧ ∃ a, PosLag.At U U (S (H:ℤ)) a k} H := by
  dsimp only
  refine ⟨?_,?_,shear_delays _,shear_lags _ (by positivity)⟩ <;>
    rw [shear_size] <;> simp [Route.digits_unary]

end WilliamsSSE.Paper.Fast.Witness
end
