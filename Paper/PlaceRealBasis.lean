import Paper.PlaceRankExact

/-! # The chosen units themselves give a basis modulo powers -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Central.Criteria
open Williams Williams.Components Williams.PositiveDelay Williams.StationaryTriangles
open WilliamsSSE.Signed (Mat)
open Matrix Polynomial NumberField
variable {n p d : ℕ} {A : Mat n n}
variable [ir : Fact (Irreducible (poly A))] [NeZero n]

variable {G : Type} [CommGroup G] [Fact p.Prime]
  {t : Fin d → Check G p} {u : Fin d → G}

theorem unit_basis [Module.Finite (ZMod p) (Powers G p)]
    (w : Module.finrank (ZMod p) (Powers G p) ≤ d) (e : (minor t u).det ≠ 0) :
    ∃ b : Module.Basis (Fin d) (ZMod p) (Powers G p),
      ∀ i, b i = (project G p (u i)).toAdd := by
  let v : Fin d → Powers G p := fun i => (project G p (u i)).toAdd
  have li : LinearIndependent (ZMod p) v :=
    LinearIndependent.of_comp (linear (p:=p) (bundle t))
      (Matrix.linearIndependent_cols_of_det_ne_zero e)
  have c : Fintype.card (Fin d) = Module.finrank (ZMod p) (Powers G p) := by
    rw [(LinearEquiv.ofBijective _ (basis_of_minor w e)).finrank_eq,Module.finrank_pi]
  exact ⟨basisOfLinearIndependentOfCardEqFinrank' v li c,
    congrFun (coe_basisOfLinearIndependentOfCardEqFinrank' v li c)⟩

theorem sample_basis (h : PrimitiveGraph A) (a : IsUnit (ints A))
    (s : Fin d → Sample A p) (x : Fin d → group A false) (w : rankLimit A p ≤ d)
    (e : (minor (fun i => (s i).test) x).det ≠ 0) :
    ∃ b : Module.Basis (Fin d) (ZMod p) (Powers (group A false) p),
      ∀ i, b i = (project _ p (x i)).toAdd := by
  let := (rank_bound p h a).1
  exact unit_basis ((rank_bound p h a).2.trans w) e

end WilliamsSSE.Paper.Central.Criteria
end
