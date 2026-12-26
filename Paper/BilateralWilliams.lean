import Paper.BilateralChain
import Paper.BilateralFull
import Paper.BilateralTopology

/-!
# Williams' classification, including empty presentations
-/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Conjugacy
open scoped Classical

/-- Two-sided conjugacy of the edge shifts of two square matrices. -/
def EdgeConjugate (A B : Square) : Prop :=
  Conjugate (edgeGraph A.2) (edgeGraph B.2)

theorem classification (A B : Square) : EdgeConjugate A B ↔ SSE A B := by
  rw [EdgeConjugate,topological_iff,finite_chain]
  exact ⟨fun e => (edge_step A.2).join (e.sse.join (edge_step B.2).rev),along⟩

theorem computable_conjugacy :
    ComputablePred (fun p : WilliamsSSE.Code × WilliamsSSE.Code =>
      EdgeConjugate (decode p.1) (decode p.2)) := by
  have eq : (fun p : WilliamsSSE.Code × WilliamsSSE.Code =>
      EdgeConjugate (decode p.1) (decode p.2)) =
      (fun p => SSE (decode p.1) (decode p.2)) :=
    funext fun _ => propext (classification _ _)
  rw [eq]
  exact strongShiftEquivalence_decision

end WilliamsSSE.Paper.Conjugacy
end
