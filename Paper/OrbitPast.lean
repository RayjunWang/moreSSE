import Paper.OrbitDelay

/-! # The coefficient one half in the past-mass inequality -/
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


def lengthFactor (m i j : ℕ) : ℕ := 1 + 2 * fee m i * 2^(j+i) * j

def spacings (m i j N : ℕ) : ℕ := (N+1) * lengthFactor m i j

theorem spacing_bound (h : 2 ≤ m) :
    (N:ℝ) * spacing m l r ≤ spacings m l.length r.length N := by
  have b : multiplier r.length ≤ (2:ℝ)^r.length*r.length :=
    mul_le_mul_of_nonneg_right (sub_le_self _ zero_le_one) (by positivity)
  have y : spacing m l r ≤ (lengthFactor m l.length r.length : ℝ) := by
    have q := mul_le_mul (mul_le_mul_of_nonneg_left (fee_ge h (le_refl l.length))
      (by norm_num : (0:ℝ) ≤ 2)) b (multiplier_nonneg _) (by positivity)
    have u := mul_le_mul_of_nonneg_right q (by positivity : (0:ℝ) ≤ 2^l.length)
    simp only [spacing,lengthFactor,Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,
      Nat.cast_one,pow_add]
    linarith only [u]
  rw [spacings,Nat.cast_mul]
  exact (mul_le_mul_of_nonneg_left y (by positivity : (0:ℝ) ≤ N)).trans
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.le_succ _)) (by positivity))

theorem Controlled.past (p : Controlled f l r m d)
    (v : horizon r.length N (spacings m l.length r.length N)+l.length ≤ n) :
    -f N ≤ |f 0| + toll m l.length * m + (1/2:ℝ) * mass (diff f) N n := by
  have a : 0 < spacings m l.length r.length N := by unfold spacings lengthFactor; positivity
  have z := expense p.mreal p.small p.large p.stops a (spacing_bound p.two) v
  linarith only [z, unweighted p.mreal p.small (by positivity) p.seed N,initial f N]

end WilliamsSSE.Paper.Orbit
end
