import Paper.SeriesAlgebra

/-! # Scaling the coefficients gives every absolutely summable sequence -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Series
open Williams Williams.Rounding Williams.Crossing Filter
open scoped Topology

variable {r b : ℝ} {f : Rounding.S}

def coordinates (h : 0 < r) : disk h →+ Sequence where
  toFun x := ⟨part r (x:Rounding.S),scaled_mem h x⟩
  map_zero' := by
    apply lp.ext
    funext n
    change part r 0 n = 0
    simp [part]
  map_add' x y := by
    apply lp.ext
    funext n
    change part r ((x:Rounding.S)+(y:Rounding.S)) n =
      part r x n + part r y n
    simp [part,add_mul]

theorem apply_coord (h : 0 < r) (x : disk h) (i : ℕ) :
    coordinates h x i = PowerSeries.coeff i (x:Rounding.S) * r^i := rfl

theorem injective (h : 0 < r) : Function.Injective (coordinates h) := by
  intro x y e
  apply Subtype.ext
  apply PowerSeries.ext
  intro i
  have a := congrArg (fun z : Sequence => z i) e
  simp only [apply_coord] at a
  exact mul_right_cancel₀ (pow_ne_zero i h.ne') a

theorem surjective (h : 0 < r) : Function.Surjective (coordinates h) := by
  intro x
  let f := PowerSeries.mk fun i => x i / r^i
  have e : part r f = (fun i => x i) := by
    funext i
    unfold f
    rw [part,PowerSeries.coeff_mk,div_mul_cancel₀ _ (pow_ne_zero i h.ne')]
  have a : Summable (fun i => ‖part r f i‖) := by
    rw [e]
    exact (scaled_one x).summable
  have m : Inside r f := by
    apply (sum_iff h.le).mp
    simpa only [Real.norm_eq_abs,part_abs h.le] using a
  exact ⟨⟨f,m⟩,lp.ext e⟩

theorem scalar (h : 0 < r) (c : ℝ) (x : disk h) :
    coordinates h (c • x) = c • coordinates h x := by
  apply lp.ext
  funext n
  change part r (c • (x:Rounding.S)) n = c * part r x n
  simp [part,mul_assoc]

end WilliamsSSE.Paper.Series
end
