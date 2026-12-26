import Paper.ConeCoordinates

/-!
# A functional scaled by time cannot have larger growth
-/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Stationary
open Williams Williams.Components Williams.PositiveDelay Matrix Filter Topology
open WilliamsSSE.Signed (Mat)
open WilliamsSSE.Perron (realM realM_pow Both other)
variable {m n : ℕ} {A : Mat m m} {B : Mat n n} {r s : ℝ}
  {x y : Fin m → ℝ} {u v : Fin n → ℝ}

def Scaled (F : D A →ₗ[ℤ] ℝ) (s : ℝ) : Prop :=
  ∀ z, F (time A z) = s⁻¹ * F z

namespace Scaled

variable {F : D A →ₗ[ℤ] ℝ}

theorem levels (g : Scaled F s) (i : ℕ) (a : Column m) :
    F (atLevel A i a) = s⁻¹^i * F (atLevel A 0 a) := by
  induction i with
  | zero => simp
  | succ i ih => rw [← time_at,g,ih,pow_succ',mul_assoc]

theorem unraise (g : Scaled F s) (k : ℕ) (a : Column m) :
    s⁻¹^k * F (atLevel A 0 (ints (A^k) *ᵥ a)) = F (atLevel A 0 a) := by
  rw [← g.levels]
  have p := raise_by (A := A) 0 k a
  rw [zero_add] at p
  rw [p]

theorem smaller (g : Scaled F s) (h : PerronPair A r x y) (e : r < s) : F = 0 := by
  have hs := lt_trans h.rate e
  have q := tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg h.rate.le hs.le)
    ((div_lt_one hs).mpr e)
  apply LinearMap.ext
  intro z
  obtain ⟨i,a,rfl⟩ := represent z
  have l := q.mul (h.linear_limit F a)
  have t : Tendsto (fun _ : ℕ => F (atLevel A 0 a)) atTop (𝓝 (0 : ℝ)) := by
    rw [zero_mul] at l
    apply l.congr'
    exact Eventually.of_forall (fun k => by
      dsimp only
      rw [← mul_assoc,← mul_pow,div_eq_mul_inv,mul_right_comm,mul_inv_cancel₀ h.rate.ne',
        one_mul,g.unraise])
  have t₀ : F (atLevel A 0 a) = 0 := tendsto_nhds_unique tendsto_const_nhds t
  rw [g.levels,t₀,mul_zero]
  rfl

theorem leading (g : Scaled F r) (h : PerronPair A r x y) (z : D A) :
    F z = (samples F ⬝ᵥ x) * h.functional z := by
  obtain ⟨i,a,rfl⟩ := represent z
  have t := h.linear_limit F a
  have e : F (atLevel A 0 a) = (samples F ⬝ᵥ x) * dot y a :=
    tendsto_nhds_unique tendsto_const_nhds
      (t.congr' (Eventually.of_forall fun k => g.unraise k a))
  rw [g.levels,e,h.eval_level,mul_left_comm]

end Scaled

end WilliamsSSE.Paper.Stationary
end
