import Paper.OrbitWeight

/-! # Inverting a list of contractive factors on a finite interval -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Orbit
open Finset
variable {l r : List ℂ} {a b : ℂ} {x y : Seq} {i j k n m d N R : ℕ}
  {A B C D K α : ℝ}

variable {u : ℝ}

theorem peel (h : 2 ≤ K) (t : 0 ≤ u) (s : u ≤ 1)
    (p : K * ‖a‖ ≤ K-2) (x : Seq) (n : ℕ) :
    cost K u x n ≤ K^2 * ‖x 0‖ + 2*K * cost K u (factor a x) n := by
  have z := sum_le_sum (s:=range n) (fun i _ => step h t s p x i)
  rw [sum_add_distrib,← mul_sum,← mul_sum,← mul_sum] at z
  have b : cost K u x n + weight K u n * ‖x n‖ =
      (∑ i ∈ range n, weight K u (i+1)*‖x (i+1)‖) + K*‖x 0‖ := by
    unfold cost
    rw [← sum_range_succ,sum_range_succ']
    simp [weight]
  have k : 0 ≤ K := by linarith
  have v := mul_nonneg k (mul_nonneg (k.trans (weight_lower t K n)) (norm_nonneg (x n)))
  unfold cost at b ⊢
  linarith only [z,v,congrArg (K * ·) b]

def toll (K : ℝ) (d : ℕ) := (K^2+4*K)^d

theorem toll_one (h : 2 ≤ K) (d : ℕ) : 1 ≤ toll K d :=
  one_le_pow₀ (by linarith only [h,sq_nonneg K])

theorem charge (h : 2 ≤ K) (f : 1 ≤ B) (p : 0 ≤ A) (q : 0 ≤ D) :
    K^2*A + 2*K*(B*(2*A+D)) ≤ (K^2+4*K)*B*(A+D) := by
  have k : 0 ≤ K := by linarith
  have z : A ≤ B*(A+D) :=
    (le_add_of_nonneg_right q).trans (le_mul_of_one_le_left (add_nonneg p q) f)
  have c : 0 ≤ 2*K*B*D := by positivity
  linarith only [mul_le_mul_of_nonneg_left z (sq_nonneg K),c]

theorem backward (h : 2 ≤ K) (t : 0 ≤ u) (s : u ≤ 1)
    (p : Small K l) (q : 0 ≤ A) (g : Seed x l.length A) (n : ℕ) :
    cost K u x n ≤ toll K l.length * (A + cost K u (apply l x) n) := by
  induction l generalizing A x with
  | nil =>
    rw [List.length_nil,toll,pow_zero,one_mul,apply]
    exact le_add_of_nonneg_left q
  | cons a l ih =>
    have z := ih p.tail (by positivity : 0 ≤ 2*A) (g.next (p.unit h))
    have v := g 0 (by simp)
    have b := add_le_add (mul_le_mul_of_nonneg_left v (sq_nonneg K))
      (mul_le_mul_of_nonneg_left z (show 0 ≤ 2*K by linarith))
    rw [List.length_cons,apply,show toll K (l.length+1)=(K^2+4*K)*toll K l.length by
      rw [toll,pow_succ',toll]]
    exact (peel h t s p.head x n).trans (b.trans (charge h (toll_one h _)
      q (cost_nonneg h t _ _)))

end WilliamsSSE.Paper.Orbit
end
