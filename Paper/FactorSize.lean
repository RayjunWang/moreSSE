import Paper.FactorVector

/-! # Coefficient budgets for explicit polynomial products -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Factorial
open Williams WilliamsSSE.Bridge Polynomial
open Williams.Restriction Williams.Restriction.Stable Williams.Restriction.Truncation
open Williams.Layer Symbols
variable {N n j m k : ℕ} {u v z : Z} {R : Type} [CommRing R]
open Williams.Rounding
variable {a b : ℕ}

def clip (n : ℕ) (p : Z) : Z := PowerSeries.trunc (n+1) (p : PowerSeries ℤ)

theorem clip_coeff (n : ℕ) (p : Z) (i : ℕ) :
    (clip n p).coeff i = if i ≤ n then p.coeff i else 0 := by
  simp only [clip,PowerSeries.coeff_trunc,Polynomial.coeff_coe,Nat.lt_succ_iff]

theorem clip_degree (n : ℕ) (p : Z) : (clip n p).natDegree ≤ n := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro i h
  rw [clip_coeff,if_neg h.not_ge]

theorem clip_low (n : ℕ) (p : Z) : reduce (n+1) (clip n p) = reduce (n+1) p := by
  rw [← sub_eq_zero,← map_sub]
  apply Ideal.Quotient.eq_zero_iff_mem.mpr
  apply Ideal.mem_span_singleton.mpr
  apply X_pow_dvd_iff.mpr
  intro i h
  rw [coeff_sub,clip_coeff,if_pos (by omega),sub_self]

def Small (a : ℕ) (x : Z) := Size 1 (2^a) (series x)

namespace Small

theorem bigger (u : Small a z) (e : a ≤ b) : Small b z :=
  Size.relax u (pow_le_pow_right₀ (by norm_num) e)

theorem zero (a : ℕ) : Small a 0 := by
  unfold Small
  rw [map_zero]
  exact .zero (by positivity)

theorem one (a : ℕ) : Small a 1 := by
  unfold Small
  rw [map_one]
  exact fun m => (norm_one _ _).le.trans (one_le_pow₀ (by norm_num))

theorem monomial (n : ℕ) : Small 0 (X^n) := by
  unfold Small
  rw [map_pow,series_X,pow_zero]
  simpa only [one_pow] using Size.xpow (by norm_num : (0:ℝ) ≤ 1) n

theorem variableX : Small 0 X := by simpa using monomial 1

theorem neg (h : Small a u) : Small a (-u) := by
  unfold Small
  rw [map_neg]
  exact Size.neg h

theorem mul (h : Small a u) (t : Small b v) : Small (a+b) (u*v) := by
  unfold Small
  rw [map_mul,pow_add]
  exact Size.mul (by norm_num) h t

theorem sub (h : Small a u) (t : Small a v) : Small (a+1) (u-v) := by
  unfold Small
  rw [map_sub,pow_succ,mul_two]
  exact Size.sub (by norm_num) h t

theorem add (h : Small a u) (t : Small a v) : Small (a+1) (u+v) := by
  rw [← sub_neg_eq_add]
  exact h.sub t.neg

theorem cut (h : Small a z) (n : ℕ) : Small a (clip n z) := by
  intro m
  refine le_trans (b := Rounding.norm 1 m (series z)) (Finset.sum_le_sum fun i _ => ?_) (h m)
  simp only [entry,series_coeff,clip_coeff]
  split
  · exact le_rfl
  · simp

theorem coeff (h : Small a z) (i : ℕ) : |z.coeff i| ≤ (2:ℤ)^a := by
  have y : entry 1 (series z) i ≤ (2:ℝ)^a :=
    (Finset.single_le_sum (f:=entry 1 (series z)) (fun _ _ => entry_pos (by norm_num) _ _)
      (Finset.mem_range.mpr (Nat.lt_succ_self i))).trans (h i)
  simp only [entry,series_coeff,one_pow,mul_one] at y
  exact_mod_cast y

theorem factor (h : Small a z) : Small (a+1) (1-z*X) :=
  (one _).sub (h.mul variableX)

theorem folded (t : List ℕ) : Small (2*t.length) (fold t) := by
  induction t with
  | nil => exact zero _
  | cons i t ih =>
    have e := monomial i
    have f : Small 1 (1-X*X^i) := (one _).sub (variableX.mul e)
    have g := ih.mul f
    rw [List.length_cons,show 2*(t.length+1) = 2*t.length+1+1 by omega]
    exact (e.bigger (Nat.zero_le _)).add g

theorem coded (v : SG.Vector N) : Small (2*(N*N)) (code v) :=
  (folded _).bigger (Nat.mul_le_mul_left 2 (length _))

theorem geometric_size (h : Small a z) (j : ℕ) :
    Small (j*(a+1)) (geometric z j) := by
  induction j with
  | zero => exact zero _
  | succ j ih =>
    rw [geometric,Nat.succ_mul,show j*(a+1)+(a+1) = a+j*(a+1)+1 by omega]
    exact (one _).add (h.mul ih)

end Small

end WilliamsSSE.Paper.Factorial
end
