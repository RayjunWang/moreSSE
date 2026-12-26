import Paper.SftCode
import Paper.SftEdges
import Paper.SftConjugacy
import Paper.BilateralWilliams

/-!
# Uniform decision for two lists of forbidden words
-/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Conjugacy.SFT
open scoped Classical
variable {s t : Presentation} {k : ℕ}

theorem classification_lists (s t : Presentation) :
    Equivalent s t ↔ SSE (decode (presentationCode s)) (decode (presentationCode t)) := by
  rw [equivalent_iff,topological_iff,decoded,decoded,finite_chain]
  constructor
  · exact fun e => e.sse
  · intro h
    exact (block_edges (graph s)).trans ((along h).trans (block_edges (graph t)).symm)

theorem computable_lists :
    ComputablePred (fun p : Presentation × Presentation => Equivalent p.1 p.2) := by
  obtain ⟨b,hb,e⟩ := ComputablePred.computable_iff.mp strongShiftEquivalence_decision
  have c : Primrec (fun p : Presentation × Presentation =>
      (presentationCode p.1,presentationCode p.2)) :=
    Primrec.pair (code_prim.comp Primrec.fst) (code_prim.comp Primrec.snd)
  refine ComputablePred.computable_iff.mpr ⟨_,hb.comp c.to_comp,?_⟩
  exact funext fun p => (propext (classification_lists p.1 p.2)).trans
    (congrFun e (presentationCode p.1,presentationCode p.2))

end WilliamsSSE.Paper.Conjugacy.SFT
end
