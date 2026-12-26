import Paper.SeriesSizes

/-! # Banach algebra structure on the weighted power series -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Series
open Williams Williams.Rounding Williams.Crossing Filter
open scoped Topology

variable {r b : ℝ} {f : Rounding.S}

instance diskRing (h : 0 < r) : NormedCommRing (disk h) :=
  { (inferInstance : CommRing (disk h)),
    NormedAddCommGroup.induced _ _ (coordinates h) (injective h) with
    norm_mul_le := coord_mul h }

instance diskAlgebra (h : 0 < r) : NormedAlgebra ℝ (disk h) where
  norm_smul_le c x := by
    change ‖coordinates h (c • x)‖ ≤ ‖c‖ * ‖coordinates h x‖
    rw [scalar,norm_smul]

def isometry (h : 0 < r) : disk h ≃ᵢ Sequence :=
  ⟨Equiv.ofBijective (coordinates h) ⟨injective h,surjective h⟩,
    Isometry.of_dist_eq fun _ _ => rfl⟩

instance diskComplete (h : 0 < r) : CompleteSpace (disk h) :=
  (isometry h).completeSpace

theorem norm_formula (h : 0 < r) (x : disk h) :
    ‖x‖ = ∑' i, |PowerSeries.coeff i (x:Rounding.S)| * r^i :=
  (sum_coord h x).tsum_eq.symm

theorem size_iff (h : 0 < r) (x : disk h) :
    Size r b x ↔ ‖x‖ ≤ b :=
  ⟨coord_le h x, fun u m => (coord_size h x m).trans u⟩

theorem norm_unit (h : 0 < r) : ‖(1 : disk h)‖ = 1 := by
  apply le_antisymm
  · apply (size_iff h _).mp
    intro m
    exact (Rounding.norm_one r m).le
  have a : Rounding.norm r 0 1 ≤ ‖(1 : disk h)‖ := coord_size h 1 0
  rwa [Rounding.norm_one] at a

/-- Completeness and the stated norm refer to the same multiplication as
the coefficient calculations in the proof. -/
theorem banach (h : 0 < r) :
    CompleteSpace (disk h) ∧ ‖(1 : disk h)‖ = 1 ∧
    (∀ x : disk h, ‖x‖ = ∑' i, |PowerSeries.coeff i (x:Rounding.S)| * r^i) ∧
    (∀ x y : disk h, ‖x*y‖ ≤ ‖x‖ * ‖y‖) ∧
    ∀ (c : ℝ) (x : disk h), ‖c • x‖ = |c| * ‖x‖ :=
  ⟨inferInstance,norm_unit h,norm_formula h,norm_mul_le,fun c x => by
    rw [norm_smul, Real.norm_eq_abs]⟩

end WilliamsSSE.Paper.Series
end
