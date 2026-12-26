import Paper.SftContinuity
import Paper.BilateralTopology

/-!
# Topological conjugacy on shifts defined by lists of forbidden words
-/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Conjugacy.SFT
open scoped Classical
variable {s t : Presentation} {k : ℕ}

def Equivalent (s t : Presentation) : Prop :=
  ∃ e : X s ≃ₜ X t, ∀ x, e (advance x) = advance (e x)

theorem advance_read (y : (graph s).X) :
    read (shift y 1) = advance (read y) := by
  apply (blockEquiv s).injective
  change (blockEquiv s) ((blockEquiv s).symm _) = encode (advance (read y))
  rw [Equiv.apply_symm_apply,encode_shift]
  exact congrArg (fun z => shift z 1) ((blockEquiv s).apply_symm_apply y).symm

theorem equivalent_iff (s t : Presentation) :
    Equivalent s t ↔ Conjugate (graph s) (graph t) := by
  let : TopologicalSpace (graph s).V := ⊥
  let : TopologicalSpace (graph t).V := ⊥
  let : DiscreteTopology (graph s).V := ⟨rfl⟩
  let : DiscreteTopology (graph t).V := ⟨rfl⟩
  constructor
  · rintro ⟨e,h⟩
    refine ⟨(homeo s).symm.trans (e.trans (homeo t)),fun y => ?_⟩
    change encode (e (read (shift y 1))) = shift (encode (e (read y))) 1
    rw [advance_read,h,encode_shift]
  rintro ⟨e,h⟩
  refine ⟨(homeo s).trans (e.trans (homeo t).symm),fun x => ?_⟩
  change read (e (encode (advance x))) = advance (read (e (encode x)))
  rw [encode_shift,h,advance_read]

end WilliamsSSE.Paper.Conjugacy.SFT
end
