import Paper.OrbitPast

/-! # Using the small-root count and the least recurrence order separately -/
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


theorem Controlled.stable_at (p : Controlled f l r m d)
    (q : Least (diff f) c) (z : k ≤ d) (t : Test (companion (diff f) k))
    (v : 0 < (value f c).re) (j : recovery m l.length ≤ n) : margin m ≤ f n := by
  have w := (criterion p.mreal p.small p.large (by positivity) p.seed p.stops q).mp t
  have a : (0:ℝ) < m := by linarith only [p.mreal]
  have b : (0:ℝ) < 4*m := by positivity
  apply stable_crossing p.mreal p.small (by positivity) p.seed w t q
  · apply le_trans (mul_le_mul_of_nonneg_right (fee_ge p.two (le_refl l.length)) (by positivity))
    rw [margin,← mul_div_assoc,mul_one,le_div_iff₀ b,mul_comm]
    apply le_trans _ (le_add_of_nonneg_left a.le)
    simpa only [recovery,Nat.cast_mul,Nat.cast_ofNat] using (Nat.cast_le (α:=ℝ)).mpr j
  rw [margin,← mul_div_assoc,mul_one,div_lt_iff₀ b]
  linarith only [p.separated k z c q t v]


theorem Controlled.stable_time (p : Controlled f l r m d)
    (q : Least (diff f) c) (z : k ≤ d) (t : Test (companion (diff f) k))
    (v : 0 < (value f c).re) :
    margin m ≤ f (max N (4*m^2*fee m l.length)) := by
  apply p.stable_at q z t v
  exact le_trans (by unfold recovery; exact le_of_eq (by ring)) (le_max_right _ _)

theorem inverse_formula (m k : ℕ) : inverseCost m k = (k+1)*m^(k+2) := by
  rw [inverseCost,pow_add]; ring

theorem Controlled.dense (p : Controlled f l r m d) (w : Least (diff f) c)
    (z : k ≤ d) (u : ¬ Test (companion (diff f) k)) :
    Persistent (diff f) k (inverseCost m k) := by
  rcases alternative w.recurrence p.stops p.large with t|⟨a,e,b⟩
  · exact (u ((criterion p.mreal p.small p.large (by positivity) p.seed p.stops w).mpr t)).elim
  have j := persistent w.recurrence b (p.large a e) (p.bounded a e)
    (p.adj k z) (by positivity : (0:ℝ) ≤ m) (p.det k z w.det)
  intro i
  refine (j i).trans (mul_le_mul_of_nonneg_right ?_ (nonneg ..))
  simp only [inverseCost,Nat.cast_mul,Nat.cast_pow]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have v : (1:ℝ) ≤ m := by linarith only [p.mreal]
  exact mul_le_mul (Nat.cast_le.mpr (by omega))
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ v (le_refl k)) (by positivity))
    (by positivity) (by positivity)

end WilliamsSSE.Paper.Orbit
end
