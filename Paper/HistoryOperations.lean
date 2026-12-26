import Paper.HistoryBuffer
import Paper.PlanCircuit

/-!
# Visible operations of the verifier after recording
-/
set_option autoImplicit false
noncomputable section
namespace SSEID.Circuit.History
open Rates Binding Codec Protocol
open scoped Classical
variable {p : Params} {A B L K : Type}

variable {j : ℕ} (V : Plan p A) (w : A × Buffer p A B j)

theorem enable : ((recorded V B j).step w).isLeft = (V.step w.1).isLeft := by
  simp only [recorded,watch]
  cases V.step w.1 <;> rfl

theorem silence :
    silent (recorded V B j) w = if (V.step w.1).isLeft then
      (silent V w.1,push w.2 (w.1,none)) else w := by
  simp only [silent,recorded,watch]
  cases V.step w.1 <;> rfl

theorem header : (liveNode (recorded V B j) w).D = (liveNode V w.1).D := by
  simp only [liveNode,recorded,watch]
  cases V.step w.1 <;> rfl

theorem ask : (liveNode (recorded V B j) w).ask = (liveNode V w.1).ask := by
  simp only [liveNode,recorded,watch]
  cases V.step w.1 <;> rfl

theorem effect (m : Message p) (y : Option (Fin 4 × Reply p)) :
    (liveNode (recorded V B j) w).next m y =
    ((liveNode V w.1).next m y, if (V.step w.1).isLeft then push w.2 (w.1,none)
      else push w.2 (w.1,some ((liveNode V w.1).D,m,y))) := by
  simp only [liveNode,recorded,watch]
  cases V.step w.1 <;> rfl

end SSEID.Circuit.History
end
