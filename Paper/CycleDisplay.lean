import Paper.CycleDoubleSwap

/-!
# The native comparison exists for the aligned exchange of two cycles
-/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Cycles
open Williams Williams.Restriction Williams.Restriction.Stable
open Williams.Restriction.Truncation Williams.Layer Williams.StationaryTriangles
open WilliamsSSE.Bridge WilliamsSSE.Rotation WilliamsSSE.Detection
open Matrix Polynomial Filter WilliamsSSE.Delay Williams.PositiveDelay
variable {N k m d : ℕ} {I : Type} [Fintype I] [DecidableEq I] {e : I ↪ ℕ}
  {M : Type} [AddCommGroup M] [Module Z M]
open scoped Fin.NatCast Fin.CommRing

def exchangePair (d : ℕ) (a : M) :
    Bridge.Pair (paddedMatrix (Switch.pair d)) (paddedMatrix (Switch.pair d))
      (Switch.flip M ∘ paddedNames (Switch.both a)) (paddedNames (Switch.both a)) :=
  ⟨twiceSwap,twiceSwap,twice_comm d,twice_det,twice_det,twice_labels a,twice_stable,twice_stable⟩

theorem exchange_display {g : Fin 2 → M} (a : Model (cycle d) g)
    (h : 0 < N) (e : Four ↪ ℕ) :
    ∃ u : Lifts e N (paddedMatrix (Switch.pair d)) (paddedMatrix (Switch.pair d))
      (Switch.flip M ∘ paddedNames (Switch.both (g 0))) (paddedNames (Switch.both (g 0))),
    u.relative h = (Layers.encode h (∑ i ∈ indices N (d+1),
      (2^i*(d+1)) • generator N (2^(i+1)*(d+1)))).val := by
  obtain ⟨u⟩ := lift_pair (k := N) e (exchangePair d (g 0)) rfl (det_initial (padded_initial d))
  exact ⟨u,exchange_at (Circuit.model a) (padded_model (Switch.pair_model a))
    h (padded_initial d) u⟩

end WilliamsSSE.Paper.Cycles
end
