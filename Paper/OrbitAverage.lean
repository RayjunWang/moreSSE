import Paper.OrbitSum
import Paper.OrbitTail

/-! # Comparing past and future mass after removing the small roots -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Orbit
open Finset
variable {l r : List ℂ} {a b : ℂ} {x y : Seq} {i j k n m d N R : ℕ}
  {A B C D K α : ℝ}

variable {f : ℕ → ℝ}

theorem multiplier_nonneg (d : ℕ) : 0 ≤ multiplier d := by
  unfold multiplier
  exact mul_nonneg (sub_nonneg.mpr (one_le_pow₀ (by norm_num))) (by positivity)

theorem transfer (h : 2 ≤ K) (p : Small K l) (s : Large r)
    (e : Kills (l++r) x) (N R : ℕ) :
    R * mass (apply l x) 0 N ≤
    N * multiplier r.length * 2^l.length * mass x N (horizon r.length N R+l.length) := by
  have z : Kills r (apply l x) := by
    intro i
    rw [← append,e i]
  rw [mul_assoc ((N:ℝ) * multiplier r.length)]
  exact (averaged z s N R).trans (mul_le_mul_of_nonneg_left (forward h p x _ _)
    (mul_nonneg (by positivity) (multiplier_nonneg _)))

def spacing (K : ℝ) (l r : List ℂ) :=
  2*toll K l.length * multiplier r.length * 2^l.length

theorem expense (h : 2 ≤ K) (p : Small K l) (s : Large r)
    (e : Kills (l++r) x) (n' : 0 < R) (w : N * spacing K l r ≤ R)
    (m' : horizon r.length N R+l.length ≤ m) :
    2*toll K l.length * mass (apply l x) 0 N ≤ mass x N m := by
  have u := transfer h p s e N R
  have a := mul_le_mul_of_nonneg_left u
    (show 0 ≤ 2*toll K l.length by linarith only [toll_one h l.length])
  have b := mul_le_mul_of_nonneg_right w (nonneg x N (horizon r.length N R+l.length))
  apply le_trans _ (mono x le_rfl (Nat.add_le_add_left m' N))
  apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr n' : (0:ℝ) < R)
  unfold spacing at b
  linarith only [a,b]

theorem crossing (h : 2 ≤ K) (p : Small K l) (s : Large r)
    (q : 0 ≤ A) (g : Seed (diff f) l.length A) (e : Kills (l++r) (diff f))
    (t : Rising f N) (n' : 0 < R) (w : N * spacing K l r ≤ R)
    (m' : horizon r.length N R+l.length ≤ m)
    (v : 2*(|f 0|+toll K l.length*A+1) ≤ mass (diff f) N m) :
    1 ≤ f (N+m) := by
  have z := expense h p s e n' w m'
  linarith only [z,unweighted h p q g N,initial f N,t.total le_rfl m,v]

end WilliamsSSE.Paper.Orbit
end
