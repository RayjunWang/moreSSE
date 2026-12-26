import Paper.LimitArrows

/-!
# Convergence of the normalized powers from the transverse estimate
-/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Stationary
open Williams Williams.Components Williams.PositiveDelay Matrix Filter Topology
open WilliamsSSE.Signed (Mat)
open WilliamsSSE.Perron (realM realM_pow Both other)
variable {m n : ℕ} {A : Mat m m} {B : Mat n n} {r s : ℝ}
  {x y : Fin m → ℝ} {u v : Fin n → ℝ}

theorem remainder (h : Both A r x y) {k : ℕ} (e : 0 < k) :
    (realM A)^k - r^k • vecMulVec x y = other A r x y ^ k := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero e.ne'
  have g := h.other_iter k
  conv_lhs at g =>
    rhs
    rw [other]
  rw [Matrix.mul_sub,Matrix.mul_smul,h.iter,smul_smul,← pow_succ',← pow_succ] at g
  exact g

theorem residual_entry (h : Both A r x y) {k : ℕ} (e : 0 < k) (i j : Fin m) :
    r⁻¹^k * (realM A ^ k) i j - x i * y j = r⁻¹^k * (other A r x y ^ k) i j := by
  have t : r ≠ 0 := (lt_trans zero_lt_one h.right.larger).ne'
  rw [← remainder h e,Matrix.sub_apply,Matrix.smul_apply,vecMulVec_apply,smul_eq_mul,
      mul_sub,inv_pow,inv_mul_cancel_left₀ (pow_ne_zero k t)]

theorem normalized [Nonempty (Fin m)] (h : Both A r x y) (f : Marker.Full A) (i j : Fin m) :
    Tendsto (fun k : ℕ => r⁻¹^k * (realM A ^ k) i j) atTop (𝓝 (x i * y j)) := by
  obtain ⟨p,hp,z⟩ := f
  obtain ⟨s,hs,lt,b,_,t⟩ := h.decay z hp
  have hr : 0 < r := lt_trans hs lt
  have d := tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg hs.le hr.le)
    ((div_lt_one hr).mpr lt)
  have w := d.const_mul b
  rw [mul_zero] at w
  apply Metric.tendsto_nhds.mpr
  intro ε he
  filter_upwards [eventually_gt_atTop (0:ℕ),w.eventually (gt_mem_nhds he)] with k hk he'
  rw [Real.dist_eq,residual_entry h hk,abs_mul,abs_of_pos (pow_pos (inv_pos.mpr hr) k)]
  exact lt_of_le_of_lt (calc
    _ ≤ r⁻¹^k * (b*s^k) := mul_le_mul_of_nonneg_left (t k i j) (by positivity)
    _ = b * (s/r)^k := by rw [div_eq_mul_inv,mul_pow]; ring) he'

end WilliamsSSE.Paper.Stationary
end
