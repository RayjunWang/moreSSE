import Paper.CycleFormula
import Paper.LocalityCompare

/-!
# The self-character at the original truncation level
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

theorem action_at {P : Matrix I I Z} {g : I → M}
    (h : 0 < N) (c : Elementary.layer P 0 = 1) (r : Model P g)
    {φ : M →ₗ[Z] M} (v : Function.Bijective φ)
    (u : Lifts e N P P (φ ∘ g) g)
    {A : Matrix (Fin m) (Fin m) ℤ} {a : Fin m → M} (s : Model (Bridge.turn A) a) :
    u.relative h = (Layers.encode h (price (SG.rule N) A A (φ ∘ a) a)).val := by
  obtain ⟨j,w⟩ := fits c
  obtain ⟨H,p,l⟩ := ((Locality.exact_level h c c (Phase.names_model r v) r
    (fun _ _ => rfl) u).and (eventually_ge_atTop j)).exists
  let o := (Fintype.equivFin (Site H I)).symm
  have q := Calm.numbered (Delay.model (w.mono l) r) o
  have eq := p o
  rw [Stack.toll,Phase.name_levels,
    Phase.same_bill N φ q s (Phase.names_model q v) (Phase.names_model s v)] at eq
  exact eq.symm

def turnAction (M : Type) [AddCommGroup M] [Module Z M] : M →ₗ[Z] M :=
  LinearMap.lsmul Z M (X:Z)

theorem turn_bijective {A : Matrix (Fin m) (Fin m) ℤ} {a : Fin m → M}
    (s : Model (Bridge.turn A) a) : Function.Bijective (turnAction M) := by
  refine ⟨s.injective,?_⟩
  intro x
  obtain ⟨b,rfl⟩ := s.spans x
  refine ⟨Marks.ev (Marks.cols a (cm A)) b,?_⟩
  change (X:Z) • (∑ i, b i • Marks.cols a (cm A) i) = ∑ i, b i • a i
  rw [Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [smul_comm]
  exact congrArg (b i • ·) (congrFun (turn_iff.mp s.kills) i)

end WilliamsSSE.Paper.Cycles
end
