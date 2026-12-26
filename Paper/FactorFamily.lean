import Paper.FactorSeparate
import Paper.FactorPerron

/-! # The factorial family, including the full list of representatives -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Factorial
open Williams WilliamsSSE.Bridge Polynomial
open Williams.Restriction Williams.Restriction.Stable Williams.Restriction.Truncation
open Williams.Layer Symbols
variable {N n j m k : ℕ} {u v z : Z} {R : Type} [CommRing R]
variable (a : SG.Vector N)
open Williams.PositiveDelay
variable {i d h : ℕ}

open Matrix Williams.StationaryTriangles
variable {M : Type} [AddCommGroup M] [Module Z M]
variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  {K : Type} [Semiring K]
open Williams.Components Williams.Subdivision
variable {G : ℕ → Matrix I I ℕ}

open Signed (Mat)
variable {A : Mat m m} {B : Mat n n} {g : Fin m → Renewal.Space (basePoly N)}
  {y : Fin n → Renewal.Space (basePoly N)} {H : ℕ}

theorem shifted (hn : 0 < N) : ShiftEquivalent (source N) (representative a) :=
  (shift_iff _ _).mpr ⟨lag N,_,_,by unfold lag;omega,(numbered_lag a hn).flip⟩

def classOf (hn : 0 < N) : Partners.Classes (source N) :=
  Partners.point ⟨representative a,shifted a hn⟩

theorem enumeration (hn : 0 < N) : Function.Bijective (fun v => classOf v hn) := by
  let _ := Fintype.ofFinite (Partners.Classes (source N))
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  constructor
  · intro x y e
    exact distinct x y hn (Partners.point_eq.mp e)
  rw [← Nat.card_eq_fintype_card,← Nat.card_eq_fintype_card,Layers.vectors_card]
  exact (index hn).symm

theorem exhaustive (hn : 0 < N) (Y : Square) (h : ShiftEquivalent (source N) Y) :
    ∃! a : SG.Vector N, WilliamsSSE.SSE (representative a) Y := by
  obtain ⟨v,e⟩ := (enumeration hn).2 (Partners.point ⟨Y,h⟩)
  refine ⟨v,Partners.point_eq.mp e,?_⟩
  intro z t
  exact (enumeration hn).1 ((show classOf z hn = Partners.point ⟨Y,h⟩ from
    Partners.point_eq.mpr t).trans e.symm)

theorem named_primitive (hn : 0 < N) : PrimitiveGraph (representative a).2 :=
  (numbered_lag a hn).flip.primitive (Corners.rec_change (recur a hn) (numbers N))
    (scalar hn).1

theorem family (hn : 2 ≤ N) :
    (source N).1 = 6*N ∧ lag N = 2*(6*N) ∧
    PrimitiveGraph (source N).2 ∧
    (∃ v : Fin (source N).1 → ℕ, (∀ i, 0 < v i) ∧ v ᵥ* (source N).2 = rate N • v) ∧
    (∀ d : ℕ, ∀ [NeZero d], 0 < Periods.count d (source N).2 ↔ N < d) ∧
    Nat.card (Partners.Classes (source N)) = N.factorial ∧
    (∀ x : Stationary.Actions (source N).2 (source N).2, Stationary.realized x) ∧
    (∀ a : SG.Vector N, (representative a).1 = 18*N ∧ PrimitiveGraph (representative a).2 ∧
      Lag (representative a).2 (source N).2 (forward N) (reverse a) (lag N)) ∧
    ∀ Y : Square, ShiftEquivalent (source N) Y → ∃! a : SG.Vector N, WilliamsSSE.SSE (representative a) Y := by
  have h : 0 < N := by omega
  obtain ⟨u,t,c,y⟩ := scalar h
  exact ⟨order h,congrArg (2 * ·) (order h),u,(perron h).2,t,c,y,
    fun v => ⟨dimension v h,named_primitive v h,numbered_lag v h⟩,exhaustive h⟩

end WilliamsSSE.Paper.Factorial
end
