import Paper.CharacterDecisions

/-!
# A computable dimension-only cutoff and the unrestricted realization test
-/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.CharacterAlgorithm
open Primrec Williams.StationaryTriangles Williams.PositiveDelay
open WilliamsSSE.Signed WilliamsSSE.Characters
variable {α : Type} [Primcodable α]

open Stationary Williams.Components
variable {m n : ℕ} {A : Mat m m} {B : Mat n n}

theorem stop_prim : Primrec Obstruction.stop := by
  have b : Primrec (fun n : ℕ => 2^(n*n)) :=
    Machine.raise_prim.comp (Primrec.const 2) (nat_mul.comp Primrec.id Primrec.id)
  have h : Primrec Growth.horizon := nat_add.comp b b
  exact nat_mul.comp (nat_mul.comp (Primrec.const 32) h) h

def ordinary (f : Request → List ℕ) (p : Presentation) : ℕ :=
  zeroTest f (p,Obstruction.stop (rows p))

theorem ordinary_computable {f : Request → List ℕ} (c : Computable f) :
    Computable (ordinary f) :=
  (zero_computable c).comp (Primrec.id.pair (stop_prim.comp rows_prim)).to_comp

theorem realization :
    ∃ solve : Presentation → ℕ, Computable solve ∧
    ∀ {m n : ℕ} {A : Mat m m} {B : Mat n n} {g : D A ≃ₗ[ℤ] D B}
      {u t : Digits} {d a : ℕ}, Valid (pack A B u t d a) →
      Describes g.symm.toLinearMap (read m n u) a →
      PrimitiveGraph A → PrimitiveGraph B → ¬(m = 1 ∧ A = 1) → Ordered g →
      (solve (pack A B u t d a) = 1 ↔ WordAction g.symm) := by
  obtain ⟨f,c,h⟩ := algorithm
  refine ⟨ordinary f,ordinary_computable c,?_⟩
  intro m n A B g u t d a p r e e' j s
  exact h.zero p r e e' (Obstruction.stops e j).2 s

end WilliamsSSE.Paper.CharacterAlgorithm
end
