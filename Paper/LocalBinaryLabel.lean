import Paper.LocalBinaryTime
import Paper.LabelDomain

/-! # The complete labelled matrix is present on the output tape -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Fast.Materialize.Label

open Machine.Binary
open Machine.Bit.Tapes (stream)
open ShortLag (digits)

theorem stream_bound : Tiny Label.m (fun z => (stream z.code).length) := by
  have h : Tiny Label.m Label.m := Tiny.index
  apply ((((Tiny.const 3).mul (h.add (.const 1))).add
      ((Tiny.const 3).mul (h.mul h))).add (.const 1)).mono
  intro z
  rw [← z.code_eq]
  exact (Machine.Bit.Tapes.stream_le _).trans
    (digit_bound (bit_bounds z.query).2 (by omega))

theorem local_level :
    LocalTime Label.m code (fun z => write z.matrix 1) :=
  time.local_time stream_bound

theorem local_bits :
    BitTime code (fun z => write z.matrix 1) := by
  apply Polytime.on_bits
  apply time.rebase
  apply Tiny.index.mono
  intro z
  rw [← z.code_eq]
  refine (bit_bounds z.query).1.trans ?_
  change (input z.query).size ≤ digits (input z.query)
  rw [digits_eq]
  split
  next e => rw [e]; decide
  exact le_rfl

end WilliamsSSE.Paper.Fast.Materialize.Label
end
