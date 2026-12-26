import Paper.NormalLogarithm

/-! # One explicit subexponential factor for all the inequalities -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Normalization
open Williams Williams.Rounding Williams.Crossing Williams.Rounding.Hub
open Marker Estimate Perron Duration Filter Timing
open scoped Topology
variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  {ν ρ R₀ h r R u b : ℝ} {n m k l j N T : ℕ} {t : Pin I} {q : Pin J}

def uniformLoss (T : ℕ) : ℝ := budget T ^ 300

def factorBase (T : ℕ) (ν h : ℝ) := (ν*h)^(Timing.length T + 1)

def within (T : ℕ) (w z : ℝ) := w / uniformLoss T ≤ z ∧ z ≤ uniformLoss T * w

theorem loss_limit :
    Tendsto (fun T : ℕ => Real.log (uniformLoss T) / (Timing.length T + 1 : ℕ))
      atTop (𝓝 0) := log_limit 300

variable {p : Parameters t q m N l j h ν R₀ ρ}

theorem Chosen.budget_le (a : Chosen T p) : budget T ≤ uniformLoss T := by
  unfold uniformLoss
  rw [← a.loss]
  exact le_self_pow₀ p.s.big.le (by decide)

theorem Chosen.lower_bound (a : Chosen T p) (hs : 0 < h) (vs : 0 < ν)
    {i : ℤ} (d : ℕ) (v : -300 ≤ i) :
    factorBase T ν h ^ d / uniformLoss T ≤ p.s.val d i := by
  have g := (translate a hs vs d (-300)).1
  refine le_trans ?_ (g.trans (p.s.mono _ v))
  unfold factorBase uniformLoss
  rw [div_eq_inv_mul, show (-300:ℤ) = -((300:ℕ) : ℤ) from rfl,
    zpow_neg,zpow_natCast]

theorem Chosen.upper_bound (a : Chosen T p) (hs : 0 < h) (vs : 0 < ν)
    {i : ℤ} (d : ℕ) (v : i + d ≤ 300) :
    p.s.val d i ≤ uniformLoss T * factorBase T ν h ^ d := by
  have g := (translate a hs vs d (300-(d:ℤ))).2
  rw [sub_add_cancel,show (300:ℤ) = ((300:ℕ) : ℤ) from rfl,zpow_natCast] at g
  exact (p.s.mono _ (show i ≤ 300-(d:ℤ) by omega)).trans g

theorem Chosen.window (a : Chosen T p) (hs : 0 < h) (vs : 0 < ν)
    (d : ℕ) {i topIndex : ℤ} {x : ℝ} (l : -300 ≤ i) (u : topIndex + d ≤ 300)
    (z : p.s.val d i ≤ x ∧ x ≤ p.s.val d topIndex) :
    within T (factorBase T ν h ^ d) x :=
  ⟨(a.lower_bound hs vs d l).trans z.1,z.2.trans (a.upper_bound hs vs d u)⟩

end WilliamsSSE.Paper.Normalization
end
