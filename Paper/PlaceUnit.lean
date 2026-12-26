import Paper.PlaceAction

/-! # Integral centralizer units as units of the number field -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Central.Criteria
open Williams Williams.Components Williams.PositiveDelay Williams.StationaryTriangles
open WilliamsSSE.Signed (Mat)
open Matrix Polynomial NumberField
variable {n m l k p d r : ℕ} {A : Mat n n} {M N : ZMat n}
variable [ir : Fact (Irreducible (poly A))] [NeZero n]

variable {b : Bool}

theorem integral_action {z : FieldOf A} (e : action A z = rational M) :
    IsIntegral ℤ z := by
  apply (isIntegral_algHom_iff (action A).toRingHom.toIntAlgHom (action A).injective).mp
  change IsIntegral ℤ (action A z)
  rw [e]
  exact M.isIntegral.map rational.toIntAlgHom

theorem has_value (x : group A b) :
    ∃ z : 𝓞 (FieldOf A), action A z.val = rational (matrix x) := by
  obtain ⟨z,t⟩ := represented ((comm x).map rational)
  exact ⟨⟨z,integral_action t⟩,t⟩

def value (A : Mat n n) (b : Bool) [Fact (Irreducible (poly A))] :
    group A b →* 𝓞 (FieldOf A) where
  toFun x := (has_value x).choose
  map_one' := by
    apply RingOfIntegers.coe_injective
    apply (action A).injective
    change action A (has_value (1 : group A b)).choose.val = action A 1
    rw [(has_value (1 : group A b)).choose_spec,matrix_one,map_one,map_one]
  map_mul' x y := by
    apply RingOfIntegers.coe_injective
    apply (action A).injective
    change action A (has_value (x*y)).choose.val = action A ((has_value x).choose.val * (has_value y).choose.val)
    rw [(has_value (x*y)).choose_spec,matrix_mul,map_mul,map_mul,
      (has_value x).choose_spec,(has_value y).choose_spec]

def embedding (A : Mat n n) (b : Bool) [Fact (Irreducible (poly A))] :
    group A b →* (𝓞 (FieldOf A))ˣ := (value A b).toHomUnits

theorem value_spec (x : group A b) :
    action A (embedding A b x).val.val = rational (matrix x) := (has_value x).choose_spec

theorem injective : Function.Injective (embedding A b) := by
  intro x y eq
  apply matrix_inj
  apply rat_inj
  rw [← value_spec,← value_spec,eq]

end WilliamsSSE.Paper.Central.Criteria
end
