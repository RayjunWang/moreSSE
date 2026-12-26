import Paper.FramedFields
import Paper.FrameCode
import Paper.Optional
import Paper.ChoiceCircuit

/-!
# The bits observable by a fixed-width receiver
-/
set_option autoImplicit false
noncomputable section
namespace SSEID.Circuit.Messages
open Rates Binding Codec Protocol
open scoped Classical
open SSEID.Protocol.Wire.Framed
variable {X A : ℕ → Type} {S : Ports X} {Q : Ports A}

variable {d : ℕ → ℕ} {e : ∀ n, A n ≃ Vec (d n)}

def flag : Ports (fun _ => Bool) := fun _ => single id

/-- The length test and the payload padded or truncated at the specified width.
This observation does not discard any bits the parser can use. -/
def payload (d : ℕ → ℕ) : Ports (fun _ => Bits) :=
  via (Circuit.pair flag (raw d))
    (fun n s => (decide (s.length = d n), fun i => s.getD i.val 0))

theorem payload_narrow (hd : Poly d) : Narrow (payload d) :=
  (narrow_bit.duo (narrow_raw hd)).pull _

theorem write_gates (he : ∀ n, Layout (Q n) (e n))
    {f : ∀ n, X n → A n} (hf : Gets S Q f) :
    Gets S (payload d) (fun n x => write (e n) (f n x)) := by
  apply Gets.via_iff.mpr
  apply Gets.paired
  · apply (Gets.fixed fun _ => true).congr
    intro n x
    simp [width]
  apply (hf.serialize he).congr
  intro n x
  funext i
  rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem (by rw [width]; exact i.isLt)]
  simp [write]

theorem parse_gates (he : ∀ n, Layout (Q n) (e n)) (hq : Narrow Q)
    {f : ∀ n, X n → Bits} (hf : Gets S (payload d) f) :
    Gets S (opt Q) (fun n x => parse (e n) (f n x)) := by
  have h := Gets.via_iff.mp hf
  have test : Test S (fun n x => (f n x).length = d n) :=
    Cheap.congr (h.fst.probe (b:=fun _ => id) (fun _ => rfl)) (by intros; simp)
  unfold parse
  exact Gets.ite hq.opt test (h.snd.deserialize he).some (Gets.fixed fun _ => none)

end SSEID.Circuit.Messages
end
