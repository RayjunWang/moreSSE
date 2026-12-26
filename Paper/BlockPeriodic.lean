import Paper.BlockStationary
import Paper.ShortGroup

/-!
# Realization of both directions and exact preservation of phases
-/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Conjugacy.HigherBlock
open WilliamsSSE.Periods Decoration
open WilliamsSSE.Signed (Mat)
open scoped Classical Fin.CommRing Fin.NatCast
variable {m n k l N : ℕ} {A : Mat m m} {B : Mat n n} {C : Mat k k}

open Stationary
namespace Expansion

def periodic (w : Expansion A B l) (N : ℕ) : ShortMap N A B :=
  ShortMap.join (inspect N w.moves)

theorem forward (w : Expansion A B l) {g : D A ≃ₗ[ℤ] D B}
    (d : Models g.symm.toLinearMap w.labels.origin 0) (N : ℕ) :
    Prescribed g.symm (w.periodic N) := by
  apply (prescribed_iff _ _).mpr
  exact ⟨0,_,_,w.raw.delayed,d,(ShortMap.tables_join _).symm⟩

theorem backward (w : Expansion A B l) {g : D A ≃ₗ[ℤ] D B}
    (d : Models g.symm.toLinearMap w.labels.origin 0) (N : ℕ) :
    Prescribed g (w.periodic N).back := by
  obtain ⟨k,Q,u,r⟩ := w.raw.delayed.back
  rw [pow_zero, Matrix.one_mul] at u
  apply (prescribed_iff _ _).mpr
  refine ⟨k,Q,_,u,reverse_model d u r,?_⟩
  rw [ShortMap.tables_back,periodic,ShortMap.tables_join]
  apply ShortMap.tables_ext
  intro i x
  rfl

theorem periodic_value (w : Expansion A B l) (x : ShortPaths N A) :
    ((w.periodic N).e x).val = w.code.e x.val := by
  obtain ⟨i,b,rfl⟩ := has_phase x
  rw [← ShortMap.eval_table, periodic, ShortMap.tables_join]
  exact (w.cycles (i.val+1) b.val).symm

theorem phase (w : Expansion A B l) (x : ShortPaths N A) (i : ℤ) (a : ℕ) (h : a < l) :
    w.labels.word (((w.periodic N).e x).val.val i).1 a = x.val.val (i+a) := by
  rw [w.periodic_value]
  exact w.window x.val i a h

end Expansion

end WilliamsSSE.Paper.Conjugacy.HigherBlock
end
