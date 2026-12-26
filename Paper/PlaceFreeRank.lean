import Paper.PlaceRealBasis

/-! # The ordered integral centralizer is a free abelian group -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Central.Criteria
open Williams Williams.Components Williams.PositiveDelay Williams.StationaryTriangles
open WilliamsSSE.Signed (Mat)
open Matrix Polynomial NumberField
variable {n p d : ℕ} {A : Mat n n}
variable [ir : Fact (Irreducible (poly A))] [NeZero n]

theorem ordered_free (a : IsUnit (ints A)) :
    Module.Free ℤ (Additive (group A true)) ∧
    Module.Finite ℤ (Additive (group A true)) ∧
    Module.finrank ℤ (Additive (group A true)) ≤ limit A := by
  let f := (logarithm A).toAdditiveLeft.toIntLinearMap
  have i : Function.Injective f := by
    intro x y e
    exact Additive.toMul.injective (faithful a (Multiplicative.toAdd.injective e))
  let g := LinearEquiv.ofInjective f i
  refine ⟨Module.Free.of_equiv g.symm,Module.Finite.equiv g.symm,?_⟩
  exact g.finrank_eq.le.trans (f.range.finrank_le.trans unit_bound)

theorem rank_ordered (p : ℕ) [Fact p.Prime] (a : IsUnit (ints A)) :
    Module.finrank (ZMod p) (Powers (group A true) p) =
    Module.finrank ℤ (Additive (group A true)) := by
  obtain ⟨_,_,_⟩ := ordered_free a
  exact mod_dimension _

theorem rank_signed (p : ℕ) [Fact p.Prime] (h : PrimitiveGraph A) (a : IsUnit (ints A)) :
    Module.finrank (ZMod p) (Powers (group A false) p) =
    Module.finrank ℤ (Additive (group A true)) + if p = 2 then 1 else 0 := by
  rw [rank_formula p h a,rank_ordered p a]

end WilliamsSSE.Paper.Central.Criteria
end
