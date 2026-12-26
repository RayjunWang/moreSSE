import Paper.FactorScalar
import Paper.SaturationRealize

/-! # The two indices for the scalar system -/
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

open Stationary Williams.Components
variable {A : Matrix (Fin m) (Fin m) ℤ} {g y : Fin m → Renewal.Space (basePoly N)}

theorem same_price (hn : 0 < N) (s : Model (turn A) g) (t : Model (turn A) y) :
    Bridge.price (SG.rule N) A A g y = 0 := by
  obtain ⟨φ,rfl,b⟩ := Phase.transfer_names t s
  exact free_scalar hn t b

theorem free_action (hn : 0 < N) (x : Stationary.Actions (baseGraph N) (baseGraph N)) :
    value N x = 0 := by
  obtain ⟨r,rfl⟩ := cases_action x
  have a := normal N
  have h := same_price hn a (a.lag r.lag)
  obtain ⟨j,z⟩ := adjust_price (l:=0) a (by rw [pow_zero,one_smul]) (chosen_spec N r)
  rw [value_of_cost (x:=r) (chosen_spec N r),← z,h,zero_add,QuotientAddGroup.eq_zero_iff]
  exact (SG.group _ _).nsmul_mem (tick_mem _ _) j

theorem trivial (hn : 0 < N) : Partners.stabilizer (baseGraph N) N = ⊥ := by
  apply eq_bot_iff.mpr
  intro z h
  obtain ⟨x,e⟩ := h
  have t := (QuotientAddGroup.eq_zero_iff _).mp (e.symm.trans (free_action hn x))
  rw [baseGraph,Renewal.no_observations (band hn) (by omega)] at t
  exact t

theorem index (hn : 0 < N) : Nat.card (Partners.Fibre (baseGraph N)) = N.factorial := by
  have u := Renewal.primitive (band hn)
  have s := Renewal.tail (band hn)
  rw [Saturation.index (A:=baseGraph N) u s,trivial hn,AddSubgroup.index_bot,Layers.vectors_card]

theorem all_realized (hn : 0 < N) (x : Stationary.Actions (baseGraph N) (baseGraph N)) :
    realized x :=
  (realized_iff (Renewal.primitive (band hn)) (Renewal.primitive (band hn))
    (Renewal.tail (band hn)) x).mpr (free_action hn x)

theorem scalar (hn : 0 < N) :
    PrimitiveGraph (baseGraph N) ∧
    (∀ d : ℕ, ∀ [NeZero d], 0 < Periods.count d (baseGraph N) ↔ N < d) ∧
    Nat.card (Partners.Fibre (baseGraph N)) = N.factorial ∧
    ∀ x : Stationary.Actions (baseGraph N) (baseGraph N), realized x :=
  ⟨Renewal.primitive (band hn),fun _ _ => Renewal.periods (band hn),index hn,all_realized hn⟩

end WilliamsSSE.Paper.Factorial
end
