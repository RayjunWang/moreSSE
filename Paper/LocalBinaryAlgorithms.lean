import Paper.LocalBinaryTest
import Paper.TimeByLength

/-! # Local time bounds for a prescribed action, a positive lag and a pivot report -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Fast

theorem requested_local : BitTest tripleCode requested :=
  Length.requested_bits.on_bits.test

theorem lag_local : BitTest tripleCode lagged :=
  Length.lag_bits.on_bits.test

theorem stationary_local : BitTest tripleCode stationary :=
  Length.stationary_bits.on_bits.test

open Route

theorem report_local : BitTime Packet.code (fun z => z.report.code) :=
  Length.report_bits.on_bits

theorem zero_local :
    BitTest (fun z : {z : Packet // z.valid} => z.val.code) (fun z => z.val.vanishes) :=
  Length.zero_bits.on_bits.test

end WilliamsSSE.Paper.Fast
end
