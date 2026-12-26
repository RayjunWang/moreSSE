import Paper.OrbitRead

/-! # Uniform integer choices for the scalar delay bound -/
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

def fee (K d : ℕ) := (K^2+4*K)^d
def interval (K d : ℕ) := 1+2*fee K d*2^d*d*2^d
def inverseCost (K d : ℕ) := K*((d+1)*(K*K^d))
def blocks (K d : ℕ) := inverseCost K d * (2*(K+fee K d*K+1))
def recovery (K d : ℕ) := 4*K*(fee K d*K)
def waiting (K d : ℕ) := spanCost d d (interval K d) d (blocks K d) + recovery K d
def margin (K : ℕ) := 1 / (4*(K:ℝ))

theorem fee_ge (h : 2 ≤ m) (w : n ≤ d) : toll m n ≤ (fee m d : ℝ) := by
  simp only [toll,fee,Nat.cast_pow,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
  have a : (2:ℝ) ≤ m := by exact_mod_cast h
  exact pow_le_pow_right₀ (by linarith only [a,sq_nonneg (m:ℝ)]) w

theorem interval_ge (h : 2 ≤ m) (w : l.length ≤ d) (v : r.length ≤ d) :
    spacing m l r ≤ (interval m d : ℝ) := by
  have s : (2:ℝ) ≤ m := by exact_mod_cast h
  have b : multiplier r.length ≤ (2:ℝ)^d*d :=
    mul_le_mul ((sub_le_self _ zero_le_one).trans (pow_le_pow_right₀ (by norm_num) v))
      (Nat.cast_le.mpr v) (by positivity) (by positivity)
  simp only [spacing,interval,Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_one]
  apply le_trans _ (le_add_of_nonneg_left zero_le_one)
  rw [mul_assoc (2 * (fee m d : ℝ)) ((2:ℝ)^d)]
  have t := mul_le_mul (mul_le_mul_of_nonneg_left (fee_ge h w) (by norm_num : (0:ℝ) ≤ 2))
    b (multiplier_nonneg _) (by positivity)
  exact mul_le_mul t (pow_le_pow_right₀ (by norm_num) w) (by positivity) (by positivity)

theorem span_le (w : l.length ≤ d) (v : r.length ≤ d) (p : k ≤ d) (m : ℕ) :
    spanCost l.length r.length (interval m d) k (blocks m d) ≤ waiting m d := by
  unfold waiting spanCost
  apply le_trans _ (Nat.le_add_right _ _)
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add le_rfl
    (Nat.mul_le_mul_right _ v)) w) (Nat.mul_le_mul_left _ p)

end WilliamsSSE.Paper.Orbit
end
