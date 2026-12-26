import Paper.PlaceRank

/-! # The dimension bound in Remark 18.7 -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Central.Criteria
open Williams Williams.Components Williams.PositiveDelay Williams.StationaryTriangles
open WilliamsSSE.Signed (Mat)
open Matrix Polynomial NumberField
variable {n m l k p d r : ℕ} {A : Mat n n} {M N : ZMat n}
variable [ir : Fact (Irreducible (poly A))] [NeZero n]

def rankLimit (A : Mat n n) (p : ℕ) := limit A + if p=2 then 1 else 0

theorem rank_bound (p : ℕ) [Fact p.Prime] (h : PrimitiveGraph A) (a : IsUnit (ints A)) :
    Module.Finite (ZMod p) (Powers (group A false) p) ∧
    Module.finrank (ZMod p) (Powers (group A false) p) ≤ rankLimit A p := by
  let q := project (group A false) p
  obtain ⟨F,w⟩ := covers (p:=p) (faithful a) (q.comp (includeOrder A))
  have e (x : Powers (group A false) p) :
      ∃ v, x=F v ∨ x=(q (negative A)).toAdd+F v := by
    obtain ⟨y,t⟩ := project_onto (Multiplicative.ofAdd x)
    obtain ⟨v,b⟩ := w (adjust h a y)
    have z : (q y).toAdd=x := congrArg Multiplicative.toAdd t
    refine ⟨v,?_⟩
    rw [← z,b,MonoidHom.comp_apply]
    rcases dichotomy h a y with u|u
    · exact Or.inl (congrArg (fun j => (q j).toAdd) u)
    · exact Or.inr ((congrArg (fun j => (q j).toAdd) u).trans
        (congrArg Multiplicative.toAdd (map_mul q _ _)))
  obtain ⟨finite,d⟩ := dimension F (fun z => neg_trivial A z) e
  rw [mod_dimension (↥(lattice (logarithm A)))] at d
  exact ⟨finite,d.trans (Nat.add_le_add_right
    ((lattice (logarithm A)).finrank_le.trans unit_bound) _)⟩

end WilliamsSSE.Paper.Central.Criteria
end
