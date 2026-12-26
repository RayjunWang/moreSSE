import Paper.PlaceLine
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.GroupTheory.SpecificGroups.Cyclic

/-! # The one-dimensional quotient which labels a residue test -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Central.Criteria
open Williams Williams.Components Williams.PositiveDelay Williams.StationaryTriangles
open WilliamsSSE.Signed (Mat)
open Matrix Polynomial NumberField
variable {n m l k p d r : ℕ} {A : Mat n n} {M N : ZMat n}
variable [Fact l.Prime] {a : ZMod l}

abbrev Residue (p l : ℕ) :=
  (ZMod l)ˣ ⧸ (powMonoidHom p : (ZMod l)ˣ →* (ZMod l)ˣ).range

theorem size (s : p ∣ l-1) : Nat.card (Residue p l) = p := by
  change Subgroup.index ((powMonoidHom p : (ZMod l)ˣ →* (ZMod l)ˣ).range) = p
  rw [IsCyclic.index_powMonoidHom_range,Nat.card_eq_fintype_card,ZMod.card_units]
  exact Nat.gcd_eq_right s

variable [Fact p.Prime]

def coordinate (s : p ∣ l-1) : Residue p l ≃* Multiplicative (ZMod p) :=
  mulEquivOfPrimeCardEq (size s) (by
    rw [Nat.card_congr Multiplicative.toAdd,Nat.card_eq_fintype_card,ZMod.card])

def read (s : p ∣ l-1) : (ZMod l)ˣ →* Multiplicative (ZMod p) :=
  (coordinate s).toMonoidHom.comp (QuotientGroup.mk' _)

theorem read_zero (s : p ∣ l-1) (x : (ZMod l)ˣ) :
    read s x = 1 ↔ ∃ y : (ZMod l)ˣ, y^p=x := by
  change coordinate s (QuotientGroup.mk x) = 1 ↔ _
  rw [← map_one (coordinate s),(coordinate s).injective.eq_iff,QuotientGroup.eq_one_iff]
  rfl

end WilliamsSSE.Paper.Central.Criteria
end
