import Paper.OrbitFilter

/-! # A linear weight estimates the first moment without a power series -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Orbit
open Finset
variable {l r : List ℂ} {a b : ℂ} {x y : Seq} {i j k n m d N R : ℕ}
  {A B C D K α : ℝ}

variable {u : ℝ}

def weight (K u : ℝ) (i : ℕ) := K + u*i
def cost (K u : ℝ) (y : Seq) (n : ℕ) := ∑ i ∈ range n, weight K u i * ‖y i‖

theorem weight_lower (t : 0 ≤ u) (K : ℝ) (i : ℕ) : K ≤ weight K u i :=
  le_add_of_nonneg_right (by positivity)

theorem cost_nonneg (h : 2 ≤ K) (t : 0 ≤ u) (y : Seq) (n : ℕ) : 0 ≤ cost K u y n :=
  sum_nonneg fun i _ => mul_nonneg ((show 0 ≤ K by linarith).trans (weight_lower t _ i))
    (norm_nonneg _)

theorem same (K : ℝ) (x : Seq) (n : ℕ) : cost K 0 x n = K * mass x 0 n := by
  simp [cost,weight,mass,mul_sum]

theorem next_weight (h : 2 ≤ K) (t : 0 ≤ u) (s : u ≤ 1)
    (p : K * ‖a‖ ≤ K-2) (i : ℕ) :
    K * weight K u (i+1) * ‖a‖ ≤ (K-1) * weight K u i := by
  have w := weight_lower t K i
  have v : 0 ≤ weight K u i := by linarith
  have e : weight K u (i+1) = weight K u i + u := by simp [weight,mul_add,add_assoc]
  rw [e]
  have z : u * (K-2) ≤ K-2 := mul_le_of_le_one_left (by linarith) s
  have b := mul_le_mul_of_nonneg_left p (add_nonneg v t)
  linarith only [z,b,w]

theorem step (h : 2 ≤ K) (t : 0 ≤ u) (s : u ≤ 1)
    (p : K * ‖a‖ ≤ K-2) (x : Seq) (i : ℕ) :
    K * (weight K u (i+1)*‖x (i+1)‖) ≤
    (K-1)*(weight K u i*‖x i‖) + 2*K*(weight K u i*‖factor a x i‖) := by
  have k : 0 ≤ K := by linarith
  have w : weight K u (i+1) ≤ 2*weight K u i := by
    simp only [weight,Nat.cast_add,Nat.cast_one,mul_add,mul_one]
    linarith only [h,s,mul_nonneg t (Nat.cast_nonneg (α:=ℝ) i)]
  have b : ‖x (i+1)‖ ≤ ‖a‖*‖x i‖ + ‖factor a x i‖ := by
    rw [← norm_mul,add_comm ‖a*x i‖]
    simpa only [factor,sub_add_cancel] using norm_add_le (factor a x i) (a*x i)
  have z := mul_le_mul_of_nonneg_left b (mul_nonneg k (k.trans (weight_lower t K (i+1))))
  have c := mul_le_mul_of_nonneg_right (next_weight h t s p i) (norm_nonneg (x i))
  have e := mul_le_mul_of_nonneg_right w (mul_nonneg k (norm_nonneg (factor a x i)))
  linarith only [z,c,e]

end WilliamsSSE.Paper.Orbit
end
