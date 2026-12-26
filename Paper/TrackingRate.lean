import Paper.TrackingIntegral

/-! # Subexponential overhead in the tracking estimate -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Tracking
open Williams Williams.Rounding Williams.Rounding.Numerical Filter
variable {I : Type} [Fintype I] [DecidableEq I] {r d e a δ : ℝ} {m k : ℕ}
  {F H : ℝ → (Matrix I I Rounding.S)ˣ} {X Y : (Matrix I I Rounding.S)ˣ}
  {t : ℕ → ℝ}
local notation "J" => Set.Icc (0:ℝ) 1
local notation "G" => (Matrix I I Rounding.S)ˣ

open scoped Topology

/-- Uniformity in the upper endpoint of the compact interval of radii. -/
theorem scale_control {R y : ℝ} {n d : ℕ} (hR : R < 1) (hr : r ≤ R)
    (h : 24 + (1 / 2) / (1 - R) ≤ y)
    (hn : (n:ℝ) ≤ y) (ha : y^33 ≤ a^d) : 24*scale r n^16 ≤ a^d := by
  have hh : 0 ≤ (1/2:ℝ)/(1-R) := div_nonneg (by norm_num) (by linarith)
  have hy : 24 ≤ y := by linarith
  have up : (1/2:ℝ)/(1-r) ≤ (1/2:ℝ)/(1-R) :=
    div_le_div_of_nonneg_left (by norm_num) (by linarith) (by linarith)
  have lo : 0 ≤ (1/2:ℝ)/(1-r) := div_nonneg (by norm_num) (by linarith)
  have sp : 0 ≤ scale r n := by unfold scale; linarith [Nat.cast_nonneg (α:=ℝ) n]
  have top : scale r n ≤ y^2 := by
    unfold scale
    nlinarith [show 0 ≤ y * (y - 2) from mul_nonneg (by linarith) (by linarith)]
  calc
    24*scale r n^16 ≤ y*(y^2)^16 :=
      mul_le_mul hy (pow_le_pow_left₀ sp top _) (by positivity) (by linarith)
    _ = y^33 := by ring
    _ ≤ a^d := ha

def Small (n : ℕ → ℕ) : Prop :=
  ∀ q : ℝ, 1 < q → ∀ᶠ T in atTop, (n T:ℝ) ≤ q^(Timing.length T+1)

theorem overhead {R : ℝ} {n : ℕ → ℕ} (hR : R < 1) (hn : Small n) (ha : 1 < a) :
    ∀ᶠ T in atTop, ∀ r : ℝ, r ≤ R → 24*scale r (n T)^16 ≤ a^(Timing.length T+1) := by
  have h : ContinuousAt (fun q : ℝ => q^33) 1 := by fun_prop
  have e : ∀ᶠ q in 𝓝[>] (1:ℝ), q^33 < a :=
    (h.continuousWithinAt.tendsto.eventually (gt_mem_nhds (by simpa using ha)))
  have right : ∀ᶠ x in 𝓝[>] (1:ℝ), 1 < x := self_mem_nhdsWithin
  obtain ⟨q,hq,u⟩ := (right.and e).exists
  obtain ⟨m,hm⟩ := pow_unbounded_of_one_lt (24 + (1/2:ℝ)/(1-R)) hq
  filter_upwards [Timing.grows_length.eventually (eventually_ge_atTop m),hn q hq]
    with T hT htn r hr
  apply scale_control hR hr _ htn
  · rw [← pow_mul,Nat.mul_comm,pow_mul]
    exact pow_le_pow_left₀ (by positivity) u.le _
  · exact hm.le.trans (pow_le_pow_right₀ hq.le (hT.trans (Nat.le_succ _)))

end WilliamsSSE.Paper.Tracking
end
