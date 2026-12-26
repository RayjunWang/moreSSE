import Paper.CycleDisplay

/-!
# Both comparisons on explicit presentations, including the one-cycle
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

theorem rotation_display {g : Fin 2 → M} (a : Model (cycle d) g)
    (h : 0 < N) :
    ∃ u : Lifts Rotation.ids N (cycle d) (cycle d) ((X:Z) • g) g,
      u.relative h = (Layers.encode h (-generator N (d+1))).val := by
  have w : Nonempty (Lifts Rotation.ids N (cycle d) (cycle d) ((X:Z)^1 • g) g) :=
    ⟨Rotation.lift a N 1⟩
  rw [pow_one] at w
  obtain ⟨u⟩ := w
  exact ⟨u,rotation_at a a h (Rotation.based d) u⟩

theorem both_displays {g : Fin 2 → M} (a : Model (cycle d) g) (h : 0 < N) :
    (∃ u : Lifts Rotation.ids N (cycle d) (cycle d) ((X:Z) • g) g,
      u.relative h = (Layers.encode h (-generator N (d+1))).val) ∧
    (∃ (e : Four ↪ ℕ) (v : Lifts e N (paddedMatrix (Switch.pair d))
      (paddedMatrix (Switch.pair d)) (Switch.flip M ∘ paddedNames (Switch.both (g 0)))
        (paddedNames (Switch.both (g 0)))),
      v.relative h = (Layers.encode h (∑ i ∈ indices N (d+1),
        (2^i*(d+1)) • generator N (2^(i+1)*(d+1)))).val) := by
  let e : Four ↪ ℕ := (Fintype.equivFin Four).toEmbedding.trans ⟨Fin.val,Fin.val_injective⟩
  exact ⟨rotation_display a h,e,exchange_display a h e⟩

end WilliamsSSE.Paper.Cycles
end
