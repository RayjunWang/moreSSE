import Paper.SaturationChart

/-! # Home-to-home edges in the cut system -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Saturation
open Williams Williams.Components Williams.PositiveDelay Matrix
open Williams.Rounding Williams.Crossing Williams.Rounding.Hub WilliamsSSE.Bridge
open Signed (Mat)
variable {m n N k : ℕ} {A : Mat m m} {I : Type} [Fintype I] [DecidableEq I]
  {s : Estimate.Scale} {r R f : ℝ} {z : Z} {w : S} {L : I → Z}
  {M : Type} [AddCommGroup M] [Module Z M] {u : Fin m → M}

open PowerSeries Filter Williams.Subdivision
variable {p q : Board I} {D B T E : Matrix I I S}
  {P Q U Y : I → S} {z₀ : S} {x y : I → ℝ} {a b l : ℝ}

variable {d : ℕ} {i j : I}
theorem late_ne {x : S} (hr : 0 < r) (p : ∃ c, 0 < c ∧ Asym r x c) (d : ℕ) :
    tailAt d x ≠ 0 := by
  obtain ⟨c,h,u⟩ := p
  obtain ⟨n,l,e⟩ := ((eventually_gt_atTop d).and
    (Tendsto.eventually u (lt_mem_nhds h))).exists
  have t : 0 < coeff n x * r^n := e
  intro z
  have b := tail_coeff d x n
  rw [z,map_zero,if_pos l] at b
  exact (pos_of_mul_pos_left t (pow_nonneg hr.le n)).ne b

theorem interface {x : S} (hr : 0 < r) (p : ∃ c, 0 < c ∧ Asym r x c)
    (u : (1-z₀)*w=1) (d : ℕ) : (1-z₀)*tailAt d x ≠ 0 := by
  intro h
  apply late_ne hr p d
  have y := congrArg (fun t => w*t) h
  simpa only [← mul_assoc,mul_comm w (1-z₀),u,one_mul,mul_zero] using y

omit [Fintype I] in
theorem some_length {G : Matrix I I S} (a : Valid G)
    (h : (1-G) i j ≠ 0) : ∃ n : ℕ, code G n i j ≠ 0 := by
  by_contra! t
  apply h
  apply PowerSeries.ext
  rintro (_|n)
  · rw [map_zero];exact (a.2 i j).1 _ (by decide)
  rw [← code_cast a,t,map_zero,Nat.cast_zero]

omit [Fintype I] in
theorem edge (v : Valid (sectionAt z₀ d D P Q))
    (t : High r k a D) (ha : 0 < a) (l : k ≤ n+1) (h : n+1 ≤ d) (i j : I) :
    code (sectionAt z₀ d D P Q) n (some i) (some j) ≠ 0 := by
  intro e
  have u := code_cast v n (some i) (some j)
  rw [e,Nat.cast_zero,sectionAt,mark_return,map_sub] at u
  have b : Rounding.Deep (d+1) ((1-z₀)*chop d P i*chop d Q j) := by
    rw [mul_comm]
    exact (tail_deep d (Q j)).mul_right _
  rw [b _ (by omega),sub_zero] at u
  have f := ha.trans_le (t i j _ l)
  rw [rtn,wt,← u,zero_mul] at f
  exact lt_irrefl _ f

end WilliamsSSE.Paper.Saturation
end
