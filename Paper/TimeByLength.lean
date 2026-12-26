import Paper.TimeLetterLength

/-! # Polynomial bit cost as a function of the encoded input length -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Fast.Length
open Matrix Williams.PositiveDelay
open Machine.Binary
open ShortLag (digits)
open Finset
variable {m n k l : ℕ}

theorem requested_bits :
    Polytime (fun x => digits (tripleCode x)) tripleCode (fun x => bit (requested x)) :=
  requested_time.rebase (Tiny.index.mono triple_low)

theorem lag_bits :
    Polytime (fun x => digits (tripleCode x)) tripleCode (fun x => bit (lagged x)) :=
  lag_time.rebase (Tiny.index.mono triple_low)

theorem stationary_bits :
    Polytime (fun x => digits (tripleCode x)) tripleCode (fun x => bit (stationary x)) :=
  stationary_time.rebase (Tiny.index.mono triple_low)

open Route

theorem report_bits :
    Polytime (fun x => digits (Packet.code x)) Packet.code (fun z => z.report.code) :=
  report_time.rebase (((Tiny.const 7).mul Tiny.index).mono packet_low)

theorem zero_bits :
    Polytime (fun z : {z : Packet // z.valid} => digits z.val.code)
      (fun z => z.val.code) (fun z => bit z.val.vanishes) :=
  zero_time.rebase (((Tiny.const 7).mul Tiny.index).mono (fun z => packet_low z.val))

end WilliamsSSE.Paper.Fast.Length
end
