import Paper.CycleNative

/-!
# Rotation and exchange for any presentation at the given level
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

theorem rotation_at {g : Fin 2 → M} (a : Model (cycle d) g)
    {P : Matrix I I Z} {x : I → M} (b : Model P x)
    (h : 0 < N) (c : Elementary.layer P 0 = 1)
    (u : Lifts e N P P ((X:Z) • x) x) :
    u.relative h = (Layers.encode h (-generator N (d+1))).val := by
  have s := Circuit.model a
  rw [← rotation_charge a N s]
  exact action_at h c b (turn_bijective s) u s

theorem exchange_at [NeZero d] {g : Fin d → M} (a : Model (Circuit.system d) g)
    {P : Matrix I I Z} {x : I → M × M} (b : Model P x)
    (h : 0 < N) (c : Elementary.layer P 0 = 1)
    (u : Lifts e N P P (Switch.flip M ∘ x) x) :
    u.relative h = (Layers.encode h
      (∑ i ∈ indices N d, (2^i*d) • generator N (2^(i+1)*d))).val := by
  have s : Model (Bridge.turn (ints (Switch.double d))) (Stack.names g g) := by
    rw [Switch.double_int]
    exact Stack.model a a
  rw [← exchange_charge a N s]
  exact action_at h c b Switch.bijective u s

end WilliamsSSE.Paper.Cycles
end
