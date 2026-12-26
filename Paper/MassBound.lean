import Paper.Products
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! # Word growth from an entrywise matrix bound -/
set_option autoImplicit false
namespace WilliamsSSE.Paper.Words
open Williams Williams.Components Williams.PositiveDelay Matrix
open WilliamsSSE.Signed (Mat)
open scoped Classical
variable {m n r k l d : ℕ} {A : Mat m m} {B : Mat n n} {C : Mat r r}
  {P : Mat m n} {Q : Mat n m} {U : Mat n r} {V : Mat r n}

open Filter Finset
variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K]

def mass (X : Matrix I J ℕ) := ∑ i, ∑ j, X i j

theorem le_mass (X : Matrix I J ℕ) (i : I) (j : J) : X i j ≤ mass X :=
  (single_le_sum (s:=univ) (f:=fun b => X i b) (fun _ _ => Nat.zero_le _) (mem_univ j)).trans
    (single_le_sum (f:=fun a => ∑ b, X a b) (fun _ _ => Nat.zero_le _) (mem_univ i))

theorem mass_le {X : Matrix I J ℕ} (h : ∀ i j, X i j ≤ d) :
    mass X ≤ Fintype.card I * (Fintype.card J * d) := by
  have t := sum_le_sum (s:=univ) (fun i _ => sum_le_sum (s:=univ) (fun j _ => h i j))
  simpa only [mass,sum_const,card_univ,smul_eq_mul] using t

theorem mass_mul (X : Matrix I J ℕ) (Y : Matrix J K ℕ) : mass (X*Y) ≤ mass X * mass Y := by
  rw [mass,mass,sum_mul]
  apply sum_le_sum
  intro i _
  simp only [Matrix.mul_apply]
  rw [sum_comm,sum_mul]
  apply sum_le_sum
  intro j _
  rw [← mul_sum]
  exact Nat.mul_le_mul_left _ (single_le_sum (f:=fun j => ∑ k, Y j k)
    (fun _ _ => Nat.zero_le _) (mem_univ j))

/-- Entropy measured by the exponential growth rate of admissible edge words.
For a graph with no sources or sinks every finite path extends in both directions. -/
def ZeroEntropy [DecidableEq I] (X : Matrix I I ℕ) :=
  Tendsto (fun k : ℕ => Real.log (mass (X^k) : ℝ) / k) atTop (nhds 0)

theorem poly_entropy [DecidableEq I] {X : Matrix I I ℕ}
    (h : ∀ᶠ k : ℕ in atTop, mass (X^k) ≤ k^d) : ZeroEntropy X := by
  have a : Tendsto (fun k : ℕ => Real.log (k:ℝ)/k) atTop (nhds 0) := by
    simpa [Function.comp_def] using
      (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp
        (tendsto_natCast_atTop_atTop (R:=ℝ))
  have b := a.const_mul (d:ℝ)
  simp only [mul_zero,← mul_div_assoc] at b
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds b
  · refine Eventually.of_forall fun i => div_nonneg ?_ (by positivity)
    cases e : mass (X^i) with
    | zero => simp
    | succ q => exact Real.log_nonneg (by exact_mod_cast Nat.succ_pos q)
  filter_upwards [h,eventually_ge_atTop 1] with k hk pk
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [← Real.log_pow]
  rcases Nat.eq_zero_or_pos (mass (X^k)) with e|e
  · rw [e,Nat.cast_zero,Real.log_zero]
    exact Real.log_nonneg (one_le_pow₀ (by exact_mod_cast pk))
  exact Real.log_le_log (by positivity) (by exact_mod_cast hk)

theorem lag_entropy [DecidableEq I] [DecidableEq J] {X : Matrix I I ℕ} {Y : Matrix J J ℕ}
    {U : Matrix I J ℕ} {W : Matrix J I ℕ} (p : Lag X Y U W k)
    (h : ∀ n, mass (Y^n) ≤ 9*(n+1)^2) : ZeroEntropy X := by
  apply poly_entropy (d:=3)
  filter_upwards [eventually_ge_atTop k,eventually_ge_atTop 1,
    eventually_ge_atTop (mass U*36*mass W)] with n hn pn mn
  have b : X^n = U*Y^(n-k)*W := by
    rw [← commute p.left,Matrix.mul_assoc,p.first,← pow_add,Nat.sub_add_cancel hn]
  have u : n-k+1 ≤ n+n := by omega
  rw [b]
  calc
    _ ≤ mass U * mass (Y^(n-k)) * mass W :=
      (mass_mul _ _).trans (Nat.mul_le_mul_right _ (mass_mul U _))
    _ ≤ mass U * (9*(n+n)^2) * mass W :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ ((h _).trans
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left u 2))))
    _ = (mass U*36*mass W) * n^2 := by ring
    _ ≤ n * n^2 := Nat.mul_le_mul_right _ mn
    _ = n^3 := by ring

end WilliamsSSE.Paper.Words
