import Paper.BoundedIterate
import Paper.BoundedWrite
import Paper.OracleSolver

/-!
# A primitive recursive decider on arbitrary matrix codes
-/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Machine.Bit.BoundedRun
open Primrec
open ShortLag (digits)
variable {Q : Type} {k t m : ℕ}

theorem realizes :
    ∃ (Q : Type) (_ : Fintype Q) (k : ℕ) (D : Device Q k),
      ∀ p : Code × Code, answer D (input p) = Recognize.algorithm p := by
  obtain ⟨Q,q,k,D,P,h⟩ := Explicit.sse
  refine ⟨Q,q,k,D,?_⟩
  intro p
  obtain ⟨t,o,w,s,g,_,e⟩ := h (decode p.1) (decode p.2)
  have r : run D (input p) = o := exact_run w s e.le
  apply Bool.eq_iff_iff.mpr
  rw [answer,r,decide_eq_true_eq,Recognize.algorithm_iff]
  exact g.symm

theorem primitive_algorithm : Primrec Recognize.algorithm := by
  obtain ⟨Q,q,k,D,r⟩ := realizes
  exact ((primitive D).comp input_primitive).of_eq r

theorem primitive_decision :
    PrimrecPred (fun p : Code × Code => SSE (decode p.1) (decode p.2)) := by
  exact (Primrec.eq.comp primitive_algorithm (Primrec.const true)).of_eq
    (fun p => Recognize.algorithm_iff p)

end WilliamsSSE.Paper.Machine.Bit.BoundedRun
end
