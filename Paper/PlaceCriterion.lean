import Paper.PlaceGeneration

/-! # The full-rank character criterion for the ordered group -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Central.Criteria
open Williams Williams.Components Williams.PositiveDelay Williams.StationaryTriangles
open WilliamsSSE.Signed (Mat)
open Matrix Polynomial NumberField
variable {n m l k p d r : ℕ} {A : Mat n n} {M N : ZMat n}
variable [ir : Fact (Irreducible (poly A))] [NeZero n]

variable [Fact p.Prime] {u : Fin d → group A false} {t : Fin d → Check (group A false) p}

theorem complete (h : PrimitiveGraph A) (a : IsUnit (ints A))
    (w : rankLimit A p ≤ d) (e : (minor t u).det ≠ 0) : Complete p u := by
  obtain ⟨f,b⟩ := rank_bound p h a
  exact complete_of_minor (b.trans w) e

theorem criterion (h : PrimitiveGraph A) (a : IsUnit (ints A))
    (w : rankLimit A p ≤ d) (e : (minor t u).det ≠ 0)
    {H : Type} [CommGroup H] [Finite H] (hp : IsPGroup p H) (f : group A true →* H) :
    f.range = Subgroup.closure (Set.range (f ∘ adjust h a ∘ u)) := by
  apply le_antisymm
  · rintro _ ⟨x,rfl⟩
    have y := (complete h a w e).generates (f.comp (adjust h a)) hp (includeOrder A x)
    rw [MonoidHom.comp_apply,retract] at y
    exact y
  · rw [Subgroup.closure_le]
    rintro _ ⟨i,rfl⟩
    exact ⟨_,rfl⟩

end WilliamsSSE.Paper.Central.Criteria
end
