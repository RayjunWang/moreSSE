import Paper.SftOverlap
import Paper.BilateralWindow

/-!
# Continuity of the block presentation in the product topology
-/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Conjugacy.SFT
open scoped Classical
variable {s t : Presentation} {k : ℕ}

open Topology Filter

theorem nearby (x : X s) (i : ℤ) (k : ℕ) :
    ∀ᶠ y : X s in 𝓝 x, block x.val i k = block y.val i k := by
  induction k generalizing i with
  | zero => exact Filter.Eventually.of_forall (fun _ => rfl)
  | succ k ih =>
    have c : Continuous (fun y : X s => y.val i) :=
      (continuous_apply i).comp continuous_subtype_val
    have f : ∀ᶠ y : X s in 𝓝 x, y.val i = x.val i :=
      ((isOpen_discrete {x.val i}).preimage c).mem_nhds (x := x) rfl
    filter_upwards [f,ih (i+1)] with y e g
    rw [block,block,e,g]

def homeo (s : Presentation) [TopologicalSpace (graph s).V]
    [DiscreteTopology (graph s).V] : X s ≃ₜ (graph s).X where
  toEquiv := blockEquiv s
  continuous_toFun := by
    have h : Continuous (fun x : X s => (encode x).val) := by
      apply continuous_pi
      intro i
      rw [continuous_iff_continuousAt]
      intro x
      refine tendsto_const_nhds.congr' ((nearby x i (width s+1)).mono (fun y h => ?_))
      change locate x i = locate y i
      exact atIndex_inj s ((locate_eq x i).trans (h.trans (locate_eq y i).symm))
    exact h.subtype_mk (fun x => (encode x).property)
  continuous_invFun := by
    have h : Continuous (fun y : (graph s).X => first y) := by
      apply continuous_pi
      intro i
      have u : Continuous (fun v : (graph s).V => (atIndex s v).headD 0) :=
        continuous_of_discreteTopology
      exact u.comp (coordinate i)
    exact h.subtype_mk (fun y => (read y).property)

end WilliamsSSE.Paper.Conjugacy.SFT
end
