import Paper.SeriesCoordinates

/-! # The norm is the least simultaneous bound on all truncations -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Series
open Williams Williams.Rounding Williams.Crossing Filter
open scoped Topology

variable {r b : ℝ} {f : Rounding.S}

theorem sum_coord (h : 0 < r) (x : disk h) :
    HasSum (entry r (x:Rounding.S)) ‖coordinates h x‖ := by
  have e : (fun i => ‖coordinates h x i‖) = entry r x := by
    funext i
    rw [Real.norm_eq_abs]
    exact part_abs h.le _ i
  rw [← e]
  exact scaled_one _

theorem coord_size (h : 0 < r) (x : disk h) :
    Size r ‖coordinates h x‖ x := by
  intro m
  have s := sum_coord h x
  rw [← s.tsum_eq]
  exact s.summable.sum_le_tsum _ (fun i _ => entry_pos h.le x i)

theorem coord_le (h : 0 < r) (x : disk h) (u : Size r b x) :
    ‖coordinates h x‖ ≤ b :=
  le_of_tendsto (sum_coord h x).tendsto_sum_nat
    (Eventually.of_forall (size_any h.le u))

theorem coord_mul (h : 0 < r) (x y : disk h) :
    ‖coordinates h (x*y)‖ ≤ ‖coordinates h x‖ * ‖coordinates h y‖ :=
  coord_le h _ ((coord_size h x).mul h.le (coord_size h y))

end WilliamsSSE.Paper.Series
end
