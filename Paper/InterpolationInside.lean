import Paper.InterpolationArc

/-! # Evaluation and cancellation at the inner radius -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Interpolation
open Williams Williams.Rounding Williams.Crossing Matrix PowerSeries Filter
open scoped Topology
variable {I : Type} [Fintype I] [DecidableEq I]
  {k d n : ℕ} {r a b h R e u u₁ u₂ z τ s : ℝ}
local notation "M" => Matrix I I Rounding.S
local notation "G" => (Matrix I I Rounding.S)ˣ
local notation "PM" => Matrix I I (Polynomial ℝ)
local notation "J" => Set.Icc (0 : ℝ) 1
local notation "V" => I → ℝ
local notation "W" => I → Rounding.S
local notation "dim" => (Fintype.card I : ℝ)
variable {H₀ H₁ H D Z : Matrix I I Rounding.S} {v₀ v₁ v l : I → Rounding.S} {x₀ x₁ : I → ℝ} {c : Rounding.S}


variable {p q : Bridge.Board I} {z₀ : Bridge.Z}
  {t : Bridge.Calibration k p q z₀ h}
  {E F : (Matrix I I Rounding.S)ˣ} {x y : I → Rounding.S}

omit [Fintype I] [DecidableEq I] in
theorem converge (hp : 0 < h) (hr : h < r) (t : Peak r b H) (i j : I) :
    Inside h (H i j) := by
  have rp := hp.trans hr
  have hn : 0 ≤ h/r := by positivity
  have su := (summable_geometric_of_lt_one hn ((div_lt_one rp).mpr hr)).mul_left b
  refine ⟨∑' n : ℕ, b*(h/r)^n,?_⟩
  intro m
  apply le_trans _ (su.sum_le_tsum (Finset.range (m+1)) (fun n _ =>
    mul_nonneg t.1 (pow_nonneg hn n)))
  refine Finset.sum_le_sum ?_
  intro n _
  have z := t.2 i j n
  rw [wt,abs_mul,abs_of_nonneg (pow_nonneg rp.le _)] at z
  have q := mul_le_mul_of_nonneg_right z (pow_nonneg hn n)
  rw [mul_assoc,← mul_pow,mul_div_cancel₀ _ rp.ne'] at q
  exact q

omit [Fintype I] [DecidableEq I] in
theorem inner_clear (hp : 0 < h) (hr : h < r) (t : Peak r b H) :
    Spec h (divisor r • H) = (1 - r⁻¹*h) • Spec h H := by
  rw [spec_smul hp.le le_rfl (divisor_inside hp.le r) (converge hp hr t),divisor_eval]

theorem kernel (t : Bridge.Calibration k p q z₀ h)
    {B : Bridge.Board I} (a : Peak t.r b (direct t.w B)) (v : V) :
    v ᵥ* Spec h (cleared (Bridge.series z₀) B.D B.entrance B.exit) = 0 ↔
    v ᵥ* Spec h (direct t.w B) = 0 := by
  have ip := IP.one.sub (Bridge.polynomial z₀)
  obtain ⟨p',σ,r₀,_⟩ := t.pole.test ip
  have ne : ev h (1-Bridge.series z₀) ≠ 0 := by
    have hr := t.positive.le
    rw [r₀.factor,ev_mul hr le_rfl (divisor_inside hr t.r)
      (show Inside h (p':S) from ⟨_,finite_weight hr p'⟩),divisor_eval,ev_poly]
    refine mul_ne_zero (ne_of_gt (sub_pos.mpr ?_))
      (r₀.certificate.live hr (t.lt.trans t.ext).le)
    rw [inv_mul_lt_iff₀ t.pole.hr,mul_one]
    exact t.lt
  rw [← clear_graph t.pole.inv]
  change v ᵥ* Spec h ((1-Bridge.series z₀) • direct t.w B) = 0 ↔ _
  rw [spec_smul t.positive.le le_rfl (poly_inside t.positive.le ip)
    (converge t.positive t.lt a),vecMul_smul,smul_eq_zero,or_iff_right ne]

end WilliamsSSE.Paper.Interpolation
end
