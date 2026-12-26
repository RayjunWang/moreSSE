import Paper.SaturationBoard

/-! # Shrinking a high-order tail by changing the radius -/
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

theorem entry_shrink (hr : 0 < r) (hR : r < R) {F : S} (g : Deep k F) (n : ℕ) :
    entry r F n ≤ (r/R)^k * entry R F n := by
  by_cases e : n < k
  · simp [entry,g n e]
  have rp : 0 < R := hr.trans hR
  have h := pow_le_pow_of_le_one (by positivity : 0 ≤ r/R)
    ((div_lt_one rp).mpr hR).le (le_of_not_gt e)
  calc
    _ = (r/R)^n * entry R F n := by
      rw [entry,entry,div_pow,mul_left_comm,div_mul_cancel₀ _ (by positivity)]
    _ ≤ _ := mul_le_mul_of_nonneg_right h (entry_pos rp.le _ _)

omit [DecidableEq I] in
theorem shrink (hr : 0 < r) (hR : r < R) (g : Vanish k D) (t : Bound R a D) :
    Bound r ((r/R)^k * a) D := by
  have rp := hr.trans hR
  have hp : 0 ≤ (r/R)^k := by positivity
  refine ⟨mul_nonneg hp t.nonneg,?_⟩
  intro m i
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (t.rows m i) hp)
  rw [Rounding.row,Rounding.row,Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [Rounding.norm,Rounding.norm,Finset.mul_sum]
  exact Finset.sum_le_sum fun n _ => entry_shrink hr hR (g i j) n

theorem shrink_time (hr : 0 < r) (hR : r < R) (a : ℝ) (hb : 0 < b) (N : ℕ) :
    ∃ m, N ≤ m ∧ (r/R)^m * a ≤ b := by
  have rp := hr.trans hR
  have t := (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity : 0 ≤ r/R)
    ((div_lt_one rp).mpr hR)).mul_const a
  rw [zero_mul] at t
  exact ((eventually_ge_atTop N).and (t.eventually (ge_mem_nhds hb))).exists

end WilliamsSSE.Paper.Saturation
end
