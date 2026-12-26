import Paper.Endpoint
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Negligible error estimates for Section 22

These analytic estimates separate the numerical part of the security
reduction from the complexity of evaluating the algorithms.
-/

set_option autoImplicit false

namespace SSEID.Rates
open Filter Topology Protocol

/-- A negligible nonnegative sequence, with index λ - 1. -/
def Negligible (f : ℕ → ℝ) : Prop :=
  (∀ n, 0 ≤ f n) ∧ ∀ k : ℕ, Tendsto (fun n : ℕ => (n : ℝ)^k * f n) atTop (𝓝 0)

/-- Eventual domination by a power of the index. -/
def Poly (s : ℕ → ℕ) : Prop :=
  ∃ k : ℕ, ∀ᶠ n in atTop, s n ≤ n ^ k

variable {f g : ℕ → ℝ} {s t : ℕ → ℕ}

theorem Negligible.of_le (hg : Negligible g) (hf : ∀ n, 0 ≤ f n)
    (h : ∀ᶠ n in atTop, f n ≤ g n) : Negligible f := by
  refine ⟨hf, fun k => squeeze_zero' ?_ ?_ (hg.2 k)⟩
  · exact Eventually.of_forall fun n => mul_nonneg (by positivity) (hf n)
  · exact h.mono fun _ hh => mul_le_mul_of_nonneg_left hh (by positivity)

theorem Negligible.add (hf : Negligible f) (hg : Negligible g) :
    Negligible (fun n => f n + g n) := by
  refine ⟨fun n => add_nonneg (hf.1 n) (hg.1 n), fun k => ?_⟩
  simpa only [zero_add,mul_add] using (hf.2 k).add (hg.2 k)

theorem Negligible.const_mul (hf : Negligible f) {c : ℝ} (hc : 0 ≤ c) :
    Negligible (fun n => c * f n) := by
  refine ⟨fun n => mul_nonneg hc (hf.1 n), fun k => ?_⟩
  have h := (hf.2 k).const_mul c
  rw [mul_zero] at h
  exact h.congr' (Eventually.of_forall fun n => mul_left_comm _ _ _)

theorem Poly.mul (hs : Poly s) (ht : Poly t) : Poly (fun n => s n * t n) := by
  rcases hs with ⟨k,hk⟩
  rcases ht with ⟨l,hl⟩
  refine ⟨k+l, (hk.and hl).mono fun n h => ?_⟩
  rw [pow_add]
  exact Nat.mul_le_mul h.1 h.2

theorem Negligible.mul (hf : Negligible f) (hs : Poly s) :
    Negligible (fun n => (s n : ℝ) * f n) := by
  rcases hs with ⟨k,hk⟩
  refine ⟨fun n => mul_nonneg (by positivity) (hf.1 n), fun l =>
    squeeze_zero' ?_ ?_ (hf.2 (l+k))⟩
  · exact Eventually.of_forall fun n =>
      mul_nonneg (by positivity) (mul_nonneg (by positivity) (hf.1 n))
  · refine hk.mono fun n hn => ?_
    simp only [pow_add,mul_assoc]
    have h : (s n : ℝ) ≤ (n : ℝ) ^ k := by exact_mod_cast hn
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h (hf.1 _))
      (by positivity)

theorem geometric {r : ℝ} (hr : 0 ≤ r) (hr' : r < 1)
    (u : ℕ → ℕ) (hu : ∀ n, n ≤ u n) : Negligible (fun n => r ^ u n) := by
  have h : Negligible (fun n => r ^ n) :=
    ⟨fun _ => pow_nonneg hr _, fun k =>
      tendsto_pow_const_mul_const_pow_of_lt_one k hr hr'⟩
  exact h.of_le (fun _ => pow_nonneg hr _) (Eventually.of_forall fun n =>
    pow_le_pow_of_le_one hr hr'.le (hu n))

theorem poly_rounds : Poly (fun n => (level n).rounds) := by
  refine ⟨2, (eventually_ge_atTop (5:ℕ)).mono fun n hn => ?_⟩
  change 3 * (n + 1 + 1) ≤ n ^ 2
  nlinarith

theorem binding : Negligible (fun n => (1/2 : ℝ) ^ (level n).tau) := by
  apply geometric (by norm_num) (by norm_num)
  intro n
  change n ≤ n + 1 + 1
  omega

theorem replay : Negligible (fun n => (3/4 : ℝ) ^ (level n).rounds) := by
  apply geometric (by norm_num) (by norm_num)
  intro n
  change n ≤ 3 * (n + 1 + 1)
  omega

theorem knowledge : Negligible (fun n => (knowledgeError (level n) : ℝ)) := by
  simpa [knowledgeError] using binding.add replay

theorem simulation (hs : Poly s) (hf : Negligible f) :
    Negligible (fun n => s n * ((level n).rounds : ℝ) * (3/4:ℝ)^(level n).rounds +
       2 * s n * ((level n).rounds : ℝ)^2 * f n) := by
  have h := (replay.mul (hs.mul poly_rounds)).add
    ((hf.mul (hs.mul (poly_rounds.mul poly_rounds))).const_mul (by norm_num : (0:ℝ) ≤ 2))
  convert h using 1
  ext n
  push_cast
  ring

theorem active (hs : Poly s) {ε : ℕ → ℚ} (he : Negligible (fun n => (ε n : ℝ))) :
    Negligible (fun n => (activeError (level n) (s n) (ε n) : ℝ)) := by
  have h := (binding.add replay).add (simulation hs he)
  convert h using 1
  ext n
  unfold activeError
  push_cast
  ring

/-- Only eventual domination matters, so the small lengths below the first
threshold do not affect negligibility. -/
theorem parameter_tendsto : Tendsto Endpoint.levelIndex atTop atTop := by
  refine tendsto_atTop.mpr fun b =>
    (eventually_ge_atTop (level b).threshold).mono fun N h => ?_
  exact Nat.le_of_succ_le_succ (Endpoint.maximal h)

theorem padding (hf : Negligible f) :
    Negligible (fun N => f (Endpoint.levelIndex N)) := by
  refine ⟨fun _ => hf.1 _, fun k => ?_⟩
  have h := ((hf.2 (3*k)).comp parameter_tendsto).const_mul ((357*27:ℝ)^k)
  rw [mul_zero] at h
  refine squeeze_zero' ?_ ?_ h
  · exact Eventually.of_forall fun N => mul_nonneg (by positivity) (hf.1 _)
  · filter_upwards [eventually_ge_atTop (level 0).threshold,
        parameter_tendsto.eventually (eventually_ge_atTop (1:ℕ))] with N hN hn
    let i := Endpoint.levelIndex N
    have hi : 1 ≤ i := hn
    have h1 : N ≤ 357 * (i+1+1)^3 := (Endpoint.length_range hN).2.le
    have h2 : N ≤ 357 * 27 * i ^ 3 := by
      calc
        _ ≤ 357 * (i+1+1)^3 := h1
        _ ≤ 357 * (3*i)^3 :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
        _ = _ := by ring
    have h3 : (N : ℝ) ≤ 357 * 27 * (i : ℝ) ^ 3 := by exact_mod_cast h2
    change (N:ℝ)^k * f i ≤ _ * ((i:ℝ)^(3*k) * f i)
    rw [← mul_assoc,pow_mul,← mul_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) h3 _) (hf.1 _)

/-- The inverse-power formulation used in the manuscript. -/
def Small (f : ℕ → ℝ) : Prop :=
  ∀ k : ℕ, 0 < k → ∀ᶠ n : ℕ in atTop, |f n| < 1 / ((n:ℝ) + 1)^k

theorem negligible_iff (hf : ∀ n, 0 ≤ f n) : Negligible f ↔ Small f := by
  constructor
  · intro h k _
    have ht := (h.2 k).const_mul ((2:ℝ)^k)
    rw [mul_zero] at ht
    filter_upwards [eventually_ge_atTop (1:ℕ),
      ht.eventually_lt_const zero_lt_one] with n hn hn'
    rw [abs_of_nonneg (hf n),lt_div_iff₀ (by positivity),mul_comm]
    have hn1 : (1:ℝ) ≤ n := by exact_mod_cast hn
    calc
      _ ≤ (2 * (n:ℝ))^k * f n :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) (by linarith) _) (hf n)
      _ < 1 := by rw [mul_pow,mul_assoc]; exact hn'
  · intro h
    refine ⟨hf,fun k => ?_⟩
    have ht : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
    refine squeeze_zero' (Eventually.of_forall fun n =>
      mul_nonneg (by positivity) (hf _)) ?_ ht
    filter_upwards [h (k+1) (by omega)] with n hn
    rw [abs_of_nonneg (hf n),lt_div_iff₀ (by positivity),pow_succ,← mul_assoc] at hn
    rw [le_div_iff₀ (by positivity)]
    calc
      _ ≤ ((n:ℝ)+1)^k * f n * ((n:ℝ)+1) := by
        gcongr
        · exact hf n
        · norm_num
      _ ≤ 1 := by rw [mul_comm _ (f n)]; exact hn.le

end SSEID.Rates
