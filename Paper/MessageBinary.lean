import Paper.MessageAddress
import Paper.IndexArithmetic

/-!
# Binary lengths and addresses give the parser's input bits
-/
set_option autoImplicit false
noncomputable section
namespace SSEID.Circuit.Messages
open Rates Binding Codec Protocol
open scoped Classical
open SSEID.Protocol.Wire.Framed
variable {X : ℕ → Type} {p : ℕ → Params} {S : Ports X}

variable {w d : ℕ → ℕ}

theorem length_bits (hw : Poly w) (hd : ∀ n, d n < 2^(w n))
    {f : ∀ n, X n → Bits} (hf : ∀ n x, (f n x).length < 2^(w n))
    (hl : Gets S (num w) (fun n x => (f n x).length))
    (hv : Gets S (raw d) (fun n x i => (f n x).getD i.val 0)) :
    Gets S (payload d) f := by
  have h := hl.eqNat hw (Gets.fixed d) hf (fun n _ => hd n)
  apply Gets.via_iff.mpr
  refine Gets.paired ?_ hv
  apply Cheap.get
  apply Cheap.congr h
  intro n x
  simp

theorem address_bits (hp : Scale p) (hw : Poly w)
    (hr : ∀ n, (p n).rounds ≤ 2^(w n)) {f : ∀ n, X n → ℕ}
    (hf : ∀ n x, f n x < 2^(w n)) (h : Gets S (num w) f) :
    Gets S (address p) f := by
  apply Gets.by_bits _ (poly_fin hp.rounds)
  intro j
  have hj := h.eqNat hw (Gets.fixed fun n => (j n).val) hf
    (fun n _ => (j n).isLt.trans_le (hr n))
  apply Cheap.congr hj
  intro n x
  simp

/-- The matching bit is the disjunction of the bitwise conjunctions.
A query outside the allowed range has no selected bit. -/
theorem hit_address {r : ℕ} (i : Fin r) (a : ℕ) :
    a = i.val ↔ ∃ j : Fin r, i = j ∧ a = j.val := by
  simp

theorem outside_address {r a : ℕ} (h : r ≤ a) (j : Fin r) : a ≠ j.val :=
  ne_of_gt (j.isLt.trans_le h)

end SSEID.Circuit.Messages
end
