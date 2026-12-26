import Paper.ShortMixing
import Paper.ShortImage
import Paper.ShortCount
import Paper.ObstructionLaws

/-!
# Theorem 1.2 with actual periodic subsystems and the forward sign convention
-/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Conjugacy
open WilliamsSSE.Periods
open WilliamsSSE.Signed (Mat)
open scoped Classical Fin.CommRing Fin.NatCast
open WilliamsSSE.Orbits
variable {m n r N : ℕ} {A : Mat m m} {B : Mat n n} {C : Mat r r}
open Stationary Williams.Components

private theorem above_zero (h : 2 ≤ N) : 0 < N := by omega

theorem mixing_paths {g : D A ≃ₗ[ℤ] D B} (h : 2 ≤ N)
    (a : PrimitiveGraph A) (b : PrimitiveGraph B)
    (t : HasLongPeriods A N) (o : Ordered g) :
    (∀ d : ℕ, 0 < d →
      Nat.card {x : (edgeGraph A).X // LeastPeriod x d} =
      Nat.card {x : (edgeGraph B).X // LeastPeriod x d}) ∧
    (WordAction g.symm ↔ Forward.omegaClass (above_zero h) (g:=g) o.1 = 0) ∧
    (∀ p : ShortMap N A B, Prescribed g.symm p ↔
      Forward.delta (above_zero h) (g:=g) o.1 p.tables = 0) ∧
    (∀ z : Obstruction.Kernel (above_zero h), z ∈ Obstruction.periodic (above_zero h) A ↔
      ∃ p : ShortMap N A A, ShortMap.character (above_zero h) p = z) := by
  have hp : 0 < N := by omega
  have tail := (all_later _ _).mp t
  refine ⟨?_,(Forward.primitive hp a b tail o).1,
    prescribed_mixing hp a b tail o,ShortMap.image hp A⟩
  intro d hd
  let : NeZero d := ⟨hd.ne'⟩
  have q : StationaryIso g := o.1
  rw [actual_count,actual_count]
  exact (q.periods d).symm

theorem finite_cutoff (a : PrimitiveGraph A) (u : ¬(m = 1 ∧ A = 1)) :
    2 ≤ Obstruction.stop m ∧ HasLongPeriods A (Obstruction.stop m) :=
  ⟨(Obstruction.stops a u).1,(all_later _ _).mpr (Obstruction.stops a u).2⟩

end WilliamsSSE.Paper.Conjugacy
end
