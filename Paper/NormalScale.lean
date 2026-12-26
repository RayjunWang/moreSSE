import Paper.NormalDepth

/-! # Comparison with the radius and subexponential losses in Section 6 -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Normalization
open Williams Williams.Rounding Williams.Crossing Williams.Rounding.Hub
open Marker Estimate Perron Duration Filter Timing
open scoped Topology
variable {I J K : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  [Fintype K] [DecidableEq K]
  {s : Scale} {ν ρ R₀ h r R u a b L μ f : ℝ} {w z : Rounding.S}
  {n d m k l j p c N B T D : ℕ}
  {t : Pin I} {q : Pin J}

variable {ι C A M : ℕ}

variable {l₀ l₁ : ℕ}


/-- The allowed factor is subexponential in the cut, even to a fixed power. -/
theorem subexponential (d : ℕ) (a : ℝ) (ha : 1 < a) :
    ∀ᶠ T in atTop, budget T ^ d ≤ a ^ (Timing.length T + 1) := by
  filter_upwards [heating ha d] with T h
  exact h.trans (pow_le_pow_right₀ ha.le (by omega))

theorem large_budget (c : ℝ) : ∀ᶠ T in atTop, c ≤ budget T := by
  filter_upwards [eventually_ge_atTop 8,
    grows_ceiling.eventually (eventually_ge_atTop (max c 1))] with T e v
  change max c 1 ≤ (ceilingSize T : ℝ) at v
  obtain ⟨r,o⟩ := max_le_iff.mp v
  exact r.trans ((le_self_pow₀ o (by decide : (6:ℕ) ≠ 0)).trans (budget_bounds e).1)

variable (p' : Parameters t q m N l j h ν R₀ ρ)

/-- The scale in the power-series estimates is the square root of epsilon
up to one budget factor. The width and the high coefficients use the same radius. -/
theorem compare_root (hp : 0 < h) (hv : 1 < ν)
    (cap : 2 / (ν * h) ≤ p'.s.L) :
    (ν*h)^(p'.n + 1) ≤ p'.s.μ ∧ p'.s.μ ≤ p'.s.L * (ν*h)^(p'.n + 1) := by
  have vp : 0 < ν := by linarith
  have a := p'.lt.trans p'.rad.order
  have z : p'.n ≤ p'.D := by
    refine le_trans ?_ p'.height
    unfold Layers durationBound seedSize
    exact le_trans (le_trans (le_trans (le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))
      (Nat.le_add_left _ _)) (Nat.le_add_right _ _)) (Nat.le_add_right _ _)
  have c := p'.traffic.drift _ z
  have e : ν*h ≤ ν*p'.R := mul_le_mul_of_nonneg_left a.le vp.le
  have u := (div_le_iff₀ (mul_pos vp hp)).mp cap
  rw [p'.traffic.size]
  constructor
  · refine le_trans (pow_le_pow_of_le_one (by positivity) (e.trans p'.traffic.upper.le)
      (Nat.le_succ p'.n)) ?_
    exact pow_le_pow_left₀ (by positivity) e _
  calc
    _ = ν^p'.n * p'.R^p'.n := mul_pow _ _ _
    _ ≤ ν^p'.n * (2*h^p'.n) := mul_le_mul_of_nonneg_left c (by positivity)
    _ = 2*(ν*h)^p'.n := by rw [mul_pow]; ring
    _ ≤ (p'.s.L * (ν*h))*(ν*h)^p'.n :=
      mul_le_mul_of_nonneg_right u (by positivity)
    _ = _ := by rw [pow_succ]; ring

structure Chosen (T : ℕ) (p : Parameters t q m N l j h ν R₀ ρ) : Prop where
  stage : p.T = T
  height : p.n = Timing.length T
  loss : p.s.L = budget T
  wider : p.R = Timing.wider p.s.L p.r
  lower : (ν*h)^(p.n+1) ≤ p.s.μ
  upper : p.s.μ ≤ p.s.L * (ν*h)^(p.n+1)

theorem choice (v : Matched t q h ν R₀ u b j) (a₀ : Ample l t)
    (co : Counts t h ν ρ l₀) (co' : Counts q h ν ρ l₁) (m N : ℕ) :
    ∀ᶠ T in atTop, ∃ p : Parameters t q m N l j h ν R₀ ρ, Chosen T p := by
  filter_upwards [all_depths v a₀ co co' m N, large_budget (2/(ν*h))] with T a c
  obtain ⟨p,pt,pn,pl,w⟩ := a
  obtain ⟨f,g⟩ := compare_root p v.source.start v.source.growth (by rw [pl]; exact c)
  exact ⟨p,pt,pn,pl,w,f,g⟩

end WilliamsSSE.Paper.Normalization
end
