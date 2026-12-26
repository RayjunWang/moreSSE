import Paper.OrbitDifferences
import Paper.OrbitReverse

/-! # Finite tail and crossing bounds for contractive recurrences -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Orbit
open Finset
variable {l r : List ℂ} {a b : ℂ} {x y : Seq} {i j k n m d N R : ℕ}
  {A B C D K α : ℝ}

variable {f : ℕ → ℝ}

theorem no_output (p : Kills l x) (K u : ℝ) (m : ℕ) : cost K u (apply l x) m = 0 := by
  simp [cost,p _]

theorem moment (h : 2 ≤ K) (p : Small K l) (q : 0 ≤ A)
    (g : Seed x l.length A) (e : Kills l x) (n m : ℕ) :
    (K+n)*mass x n m ≤ toll K l.length * A := by
  have z := backward h zero_le_one (le_refl 1) p q g (n+m)
  rw [no_output e,add_zero,cost,sum_range_add] at z
  have t : 0 ≤ cost K 1 x n := cost_nonneg h zero_le_one x n
  rw [mass,mul_sum]
  refine le_trans ?_ ((le_add_of_nonneg_left t).trans z)
  apply sum_le_sum
  intro i _
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  simp [weight,← add_assoc]

theorem stable (h : 2 ≤ K) (p : Small K l) (q : 0 ≤ A)
    (g : Seed (diff f) l.length A) (e : Kills l (diff f))
    (w : (toll K l.length * A) ≤ (K+n)*B)
    (r : ∃ m ≥ n, 2*B ≤ f m) : B ≤ f n := by
  obtain ⟨m,t,v⟩ := r
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le t
  have z := moment h p q g e n m
  have j : 0 < K+n := by linarith only [h,Nat.cast_nonneg (α:=ℝ) n]
  have b := le_of_mul_le_mul_left (z.trans w) j
  linarith only [v,b,distance f n m,le_abs_self (f (n+m)-f n)]

theorem unweighted (h : 2 ≤ K) (p : Small K l) (q : 0 ≤ A)
    (g : Seed x l.length A) (n : ℕ) :
    mass x 0 n ≤ toll K l.length * (A + mass (apply l x) 0 n) := by
  have z := backward h (le_refl 0) zero_le_one p q g n
  rw [same,same] at z
  apply le_of_mul_le_mul_left _ (show 0 < K by linarith)
  have w := mul_le_mul_of_nonneg_left
    (le_mul_of_one_le_left q (by linarith : 1 ≤ K)) (le_trans zero_le_one (toll_one h l.length))
  linarith only [w,z]

end WilliamsSSE.Paper.Orbit
end
