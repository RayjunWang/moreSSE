import Paper.NamedDetection

/-! # Tests for specified and unspecified actions on a full period table -/
set_option autoImplicit false
section
namespace WilliamsSSE.Paper.Named
open Williams Williams.PositiveDelay Williams.Components Stationary Matrix
open WilliamsSSE.Signed (Mat Chain)
variable {m n p k j q i N c d : ℕ} {A : Mat m m} {B : Mat n n} {D₁ : Mat p p}
  {U : Mat m n} {V : Mat n m} {P : Mat n p}
  {X : ZMat m n} {Y : ZMat n m} {Z : ZMat n p} {u v : SG.Vector N}
open Williams.LagSearch
variable {K : ℕ}

open Decoration
variable (r : Reader N) (a : PrimitiveGraph A) (b : PrimitiveGraph B) (t : SG.Tail A N)
    (p : Periods.Plan.Match N A B)

include a b t in
theorem variable_matches :
    occurs r A B ((SG.plan N).value p) = true ↔
    ∃ e : D B ≃ₗ[ℤ] D A, Ordered e ∧ Induces e p := by
  rw [occurs_iff r a]
  constructor
  · rintro ⟨e,h,g⟩
    exact ⟨e,h,(mixing_named a b t h p).mpr (vector_unique (vector_spec N h.1) g)⟩
  rintro ⟨e,h,g⟩
  refine ⟨e,h,?_⟩
  rw [← (mixing_named a b t h p).mp g]
  exact vector_spec N h.1

include a b t in
theorem fixed_matches (x : Rep A B) {e : D B ≃ₗ[ℤ] D A}
    (h : Ordered e) (l : Models e.toLinearMap x.U x.a) :
    prescribed r x = (SG.plan N).value p ↔ Induces e p := by
  rw [mixing_named a b t h p,vector_unique (prescribed_spec r x l) (vector_spec N h.1)]

end WilliamsSSE.Paper.Named
end
