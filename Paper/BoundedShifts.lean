import Paper.BoundedDecider
import Paper.SftDecision

/-!
# Primitive recursive conjugacy tests in both presentations
-/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Machine.Bit.BoundedRun
open Primrec
open ShortLag (digits)
variable {Q : Type} {k t m : ℕ}

open Conjugacy

theorem primitive_edge_shifts :
    PrimrecPred (fun p : Code × Code => EdgeConjugate (decode p.1) (decode p.2)) :=
  primitive_decision.of_eq (fun p => (classification (decode p.1) (decode p.2)).symm)

theorem primitive_forbidden :
    PrimrecPred (fun p : SFT.Presentation × SFT.Presentation => SFT.Equivalent p.1 p.2) := by
  have b : Primrec (fun p : SFT.Presentation × SFT.Presentation =>
      (SFT.presentationCode p.1,SFT.presentationCode p.2)) :=
    (SFT.code_prim.comp fst).pair (SFT.code_prim.comp snd)
  exact (primitive_decision.comp b).of_eq (fun p => (SFT.classification_lists p.1 p.2).symm)

end WilliamsSSE.Paper.Machine.Bit.BoundedRun
end
