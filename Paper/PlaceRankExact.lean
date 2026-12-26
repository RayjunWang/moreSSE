import Paper.PlaceQuotientSign

/-! # Exact dimension of the sign summand -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Central.Criteria
open Williams Williams.Components Williams.PositiveDelay Williams.StationaryTriangles
open WilliamsSSE.Signed (Mat)
open Matrix Polynomial NumberField
variable {n p d : ℕ} {A : Mat n n}
variable [ir : Fact (Irreducible (poly A))] [NeZero n]

theorem rank_formula (p : ℕ) [Fact p.Prime] (h : PrimitiveGraph A) (a : IsUnit (ints A)) :
    Module.finrank (ZMod p) (Powers (group A false) p) =
    Module.finrank (ZMod p) (Powers (group A true) p) + if p = 2 then 1 else 0 := by
  let := (rank_bound p h a).1
  have e := (splitOrder p h a).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr (split_onto p h a),finrank_top,split_kernel] at e
  by_cases b : p=2
  · rw [finrank_span_singleton ((sign_survives h a).mpr b)] at e
    rw [if_pos b]
    exact e.symm
  · rw [neg_trivial A b,Submodule.span_singleton_eq_bot.mpr rfl,finrank_bot] at e
    rw [if_neg b]
    exact e.symm

end WilliamsSSE.Paper.Central.Criteria
end
