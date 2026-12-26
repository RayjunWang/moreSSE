import Paper.OrbitFinish

/-! # A delay estimate uniform in the phase size and affine in the starting time -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Orbit
open Matrix Finset _root_.WilliamsSSE.Paper.Oscillation Perron Williams.PositiveDelay
variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  {P : Matrix J J ℕ} {A : Matrix I I ℕ} {w x : J → ℝ} {r : ℝ} {m n q k N : ℕ}
  {ι : J → I} {y : I → ℤ} {j : J} {z : ℂ}
open WilliamsSSE.Paper.Forms (Fits oneBit twoBit count)
variable {a b c K t d e : ℕ}

def times (d K q k a b c : ℕ) :=
  let W := waiting k d
  d + W + q * (d*K^2 * (2*exponent d a b c W + 3 + d*K))

theorem exponent_scale (d a b c W N : ℕ) :
    exponent d a b c (W*(N+1)) ≤ exponent d a b c W * (N+1) := by
  let C := 2+c+d+b
  have h : C ≤ C*(N+1) := Nat.le_mul_of_pos_right _ (by omega)
  unfold C at h
  unfold exponent rangeCost powered
  linarith only [h]

theorem rounds_scale (t : e ≤ d) (K a b c W N : ℕ) :
    rounds e K 1 (exponent d a b c (W*(N+1))) ≤
      (2*exponent d a b c W+3+d*K)*(N+1) := by
  have u : Nat.clog 2 (e*K*1) ≤ d*K :=
    (Nat.clog_le_of_le_pow (e*K*1).lt_two_pow_self.le).trans
      (by rw [mul_one];exact Nat.mul_le_mul_right _ t)
  have y : 3+d*K ≤ (3+d*K)*(N+1) := Nat.le_mul_of_pos_right _ (by omega)
  unfold rounds
  linarith only [u,y,exponent_scale d a b c W N]

theorem finish_scale (t : e ≤ d) (K q k a b c N : ℕ) :
    finish d e K q k a b c N ≤ times d K q k a b c * (N+1) := by
  have h := Nat.mul_le_mul_left q (Nat.mul_le_mul (Nat.mul_le_mul_right (K^2) t)
    (rounds_scale t K a b c (waiting k d) N))
  have u : d ≤ d*(N+1) := Nat.le_mul_of_pos_right _ (by omega)
  simp only [finish,times,mixTime,samples]
  linarith only [h,u]

theorem phaseBits_mono (t : e ≤ d) (a b : ℕ) : phaseBits d e a b ≤ phaseBits d d a b := by
  unfold phaseBits scalarBits dataBits recordBits specBits rangeBits radBits detBits
  dsimp only
  gcongr

end WilliamsSSE.Paper.Orbit
end
