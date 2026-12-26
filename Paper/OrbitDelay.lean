import Paper.OrbitEstimates

/-! # Explicit scalar delay, independent of the onset of monotonicity -/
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

theorem margin_pos (h : 2 ≤ m) : 0 < margin m := by
  have t : 0 < m := by omega
  unfold margin
  positivity

theorem Controlled.steady (p : Controlled f l r m d)
    (q : Least (diff f) c) (z : k ≤ d) (t : Test (companion (diff f) k))
    (v : 0 < (value f c).re) (j : recovery m d ≤ n) : margin m ≤ f n := by
  have w := (criterion p.mreal p.small p.large (by positivity) p.seed p.stops q).mp t
  have a : (0:ℝ) < m := by linarith only [p.mreal]
  have b : (0:ℝ) < 4*m := by positivity
  apply stable_crossing p.mreal p.small (by positivity) p.seed w t q
  · apply le_trans (mul_le_mul_of_nonneg_right (fee_ge p.two p.left) (by positivity))
    rw [margin,← mul_div_assoc,mul_one,le_div_iff₀ b,mul_comm]
    apply le_trans _ (le_add_of_nonneg_left a.le)
    simpa only [recovery,Nat.cast_mul,Nat.cast_ofNat] using (Nat.cast_le (α:=ℝ)).mpr j
  rw [margin,← mul_div_assoc,mul_one,div_lt_iff₀ b]
  linarith only [p.separated k z c q t v]

theorem Controlled.delay (p : Controlled f l r m d)
    (t : Rising f N) (s : inspect f (l++r).length) :
    ∃ n, N ≤ n ∧ n ≤ waiting m d * (N+1) ∧ margin m ≤ f n := by
  let k := scan (diff f) (l++r).length
  let c := fit (diff f) k
  have q : Least (diff f) c := p.stops.read.1
  have z : k ≤ d := p.stops.read.2.trans p.size
  have v : Pass f c := s
  by_cases e : Test (companion (diff f) k)
  · let n := waiting m d * (N+1)
    have j : recovery m d ≤ waiting m d := Nat.le_add_left _ _
    have u : 1 ≤ waiting m d := by unfold waiting spanCost; omega
    refine ⟨n,?_,le_rfl,p.steady q z e (v.resolve_left (not_not.mpr e)) ?_⟩
    · exact (Nat.le_succ _).trans (Nat.le_mul_of_pos_left _ u)
    exact j.trans (Nat.le_mul_of_pos_right _ (by omega))
  have a : 0 < m := by have := p.two;omega
  have b : (0:ℝ) < inverseCost m d := by unfold inverseCost; positivity
  have w : 0 < interval m d := by unfold interval;omega
  obtain ⟨n,x,y,j⟩ := growing p.mreal p.small p.large (by positivity) p.seed
    p.stops t (p.wall q z e) b w (interval_ge p.two p.left p.right) p.cost
  refine ⟨n,x,y.trans (Nat.mul_le_mul_right _ (span_le p.left p.right z m)),le_trans ?_ j⟩
  rw [margin,div_le_iff₀ (by positivity : (0:ℝ) < 4*m)]
  linarith only [p.mreal]

end WilliamsSSE.Paper.Orbit
end
