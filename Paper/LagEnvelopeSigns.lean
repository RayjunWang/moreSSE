import Paper.LagEnvelopeLifts

/-! # Lag exponent bounds for the uniform delay for convex combinations -/
set_option autoImplicit false
namespace WilliamsSSE.Paper.ShortLag.Majorant
variable {N : ℕ}

theorem orbit_powered {x0 x1 x2 : ℕ}
    (h0 : Upper N x0 2 1) (h1 : Upper N x1 6 2) (h2 : Upper N x2 2 1) :
    Upper N (Orbit.powered x0 x1 x2) 16 3 := by
  exact times (plus h0 h1) h2

theorem orbit_width {x0 x1 : ℕ}
    (h0 : Upper N x0 2 1) (h1 : Upper N x1 6 2) :
    Upper N (Orbit.width x0 x1) 16 3 := by
  exact orbit_powered h0 h1 h0

theorem orbit_powered_2 {x0 x1 x2 : ℕ}
    (h0 : Upper N x0 2 1) (h1 : Upper N x1 16 3) (h2 : Upper N x2 4 1) :
    Upper N (Orbit.powered x0 x1 x2) 72 4 := by
  exact times (plus h0 h1) h2

theorem orbit_rangeCost {x0 x1 x2 x3 : ℕ}
    (h0 : Upper N x0 2 1) (h1 : Upper N x1 6 2) (h2 : Upper N x2 3357005 13) (h3 : Upper N x3 2
    1) :
    Upper N (Orbit.rangeCost x0 x1 x2 x3) 3357023 13 := by
  exact plus h0 (plus (orbit_powered h0 h1 h3) h2)

theorem orbit_inputWidth {x0 x1 x2 : ℕ}
    (h0 : Upper N x0 2 1) (h1 : Upper N x1 6 2) (h2 : Upper N x2 3357005 13) :
    Upper N (Orbit.inputWidth x0 x1 x2) 3357023 13 := by
  exact orbit_rangeCost h0 h1 h2 h0

theorem orbit_detBits {x0 x1 x2 : ℕ}
    (h0 : Upper N x0 2 1) (h1 : Upper N x1 2 1) (h2 : Upper N x2 34 3) :
    Upper N (Orbit.detBits x0 x1 x2) 76 4 := by
  exact plus (times h1 h1) (times (plus h0 h2) h1)

theorem orbit_dataBits {x0 x1 x2 x3 x4 : ℕ}
    (h0 : Upper N x0 2 1) (h1 : Upper N x1 2 1) (h2 : Upper N x2 16 3) (h3 : Upper N x3 3357023
    13) (h4 : Upper N x4 78 4) :
    Upper N (Orbit.dataBits x0 x1 x2 x3 x4) 3357425 13 := by
  have u0 := plus (times (plus (plus (constant N 0) (plus h1 (plus h0 h2))) (constant N 1))
      (times (constant N 2) h1)) h3
  have u1 := times (plus (plus (constant N 0) (plus h0 h2)) (constant N 1)) (times (constant N
      2) h1)
  exact plus (plus (plus (plus (constant N 0) (plus (plus h0 u1) h4)) (constant N 1)) (plus
      (plus h0 u1) (plus h1 (plus (plus h0 h4) u0)))) (constant N 1)

theorem orbit_radBits {x0 x1 : ℕ}
    (h0 : Upper N x0 2 1) (h1 : Upper N x1 3357425 13) :
    Upper N (Orbit.radBits x0 x1) 3357428 13 := by
  exact plus (plus (constant N 0) (plus h0 h1)) (constant N 1)

theorem orbit_rangeBits {x0 x1 : ℕ}
    (h0 : Upper N x0 2 1) (h1 : Upper N x1 3357425 13) :
    Upper N (Orbit.rangeBits x0 x1) 10072284 14 := by
  exact plus (times (orbit_radBits h0 h1) h0) (orbit_radBits h0 h1)

theorem orbit_radBits_2 {x0 x1 : ℕ}
    (h0 : Upper N x0 2 1) (h1 : Upper N x1 6714851 13) :
    Upper N (Orbit.radBits x0 x1) 6714854 13 := by
  exact plus (plus (constant N 0) (plus h0 h1)) (constant N 1)

theorem orbit_rangeBits_2 {x0 x1 : ℕ}
    (h0 : Upper N x0 2 1) (h1 : Upper N x1 6714851 13) :
    Upper N (Orbit.rangeBits x0 x1) 20144562 14 := by
  exact plus (times (orbit_radBits_2 h0 h1) h0) (orbit_radBits_2 h0 h1)

theorem orbit_detBits_2 {x0 x1 x2 : ℕ}
    (h0 : Upper N x0 2 1) (h1 : Upper N x1 3 1) (h2 : Upper N x2 6714851 13) :
    Upper N (Orbit.detBits x0 x1 x2) 20144568 14 := by
  exact plus (times h1 h1) (times (plus h0 h2) h1)

theorem orbit_radBits_3 {x0 x1 : ℕ}
    (h0 : Upper N x0 2 1) (h1 : Upper N x1 20144568 14) :
    Upper N (Orbit.radBits x0 x1) 20144571 14 := by
  exact plus (plus (constant N 0) (plus h0 h1)) (constant N 1)

theorem orbit_rangeBits_3 {x0 x1 : ℕ}
    (h0 : Upper N x0 2 1) (h1 : Upper N x1 20144568 14) :
    Upper N (Orbit.rangeBits x0 x1) 60433713 15 := by
  exact plus (times (orbit_radBits_3 h0 h1) h0) (orbit_radBits_3 h0 h1)

theorem orbit_recordBits {x0 x1 x2 : ℕ}
    (h0 : Upper N x0 2 1) (h1 : Upper N x1 2 1) (h2 : Upper N x2 3357425 13) :
    Upper N (Orbit.recordBits x0 x1 x2) 90650563 15 := by
  exact plus (plus (plus (plus (plus (plus (constant N 1) (orbit_rangeBits h0 h2)) (constant N
      1)) (orbit_rangeBits_2 h0 (plus (plus h2 h2) (constant N 1)))) (constant N 1))
      (orbit_rangeBits_3 h0 (orbit_detBits_2 h0 (plus h1 (constant N 1)) (plus (plus h2 h2)
      (constant N 1))))) (constant N 1)

theorem orbit_radBits_4 {x0 x1 : ℕ}
    (h0 : Upper N x0 16 4) (h1 : Upper N x1 65 3) :
    Upper N (Orbit.radBits x0 x1) 82 4 := by
  exact plus (plus (constant N 0) (plus h0 h1)) (constant N 1)

theorem orbit_radBits_5 {x0 x1 : ℕ}
    (h0 : Upper N x0 2 1) (h1 : Upper N x1 16 3) :
    Upper N (Orbit.radBits x0 x1) 19 3 := by
  exact plus (plus (constant N 0) (plus h0 h1)) (constant N 1)

theorem orbit_specBits {x0 x1 x2 : ℕ}
    (h0 : Upper N x0 2 1) (h1 : Upper N x1 2 1) (h2 : Upper N x2 16 3) :
    Upper N (Orbit.specBits x0 x1 x2) 1352 8 := by
  have u0 := times (times h0 h0) (times h1 h1)
  exact plus (plus (constant N 2) (times (orbit_radBits_4 u0 (plus (plus (plus h2 h2) (plus h2
      h2)) (constant N 1))) u0)) (times (orbit_radBits_5 h0 h2) (constant N 2))

theorem orbit_scalarBits {x0 x1 x2 x3 : ℕ}
    (h0 : Upper N x0 2 1) (h1 : Upper N x1 2 1) (h2 : Upper N x2 16 3) (h3 : Upper N x3 3357425
    13) :
    Upper N (Orbit.scalarBits x0 x1 x2 x3) 90651936 15 := by
  exact plus (plus (plus (plus (orbit_recordBits h0 h1 h3) (orbit_specBits h0 h1 h2)) (constant
      N 1)) (orbit_radBits_5 h1 h2)) (constant N 1)

theorem orbit_phaseBits {x0 x1 x2 x3 : ℕ}
    (h0 : Upper N x0 2 1) (h1 : Upper N x1 2 1) (h2 : Upper N x2 16 3) (h3 : Upper N x3 3357023
    13) :
    Upper N (Orbit.phaseBits x0 x1 x2 x3) 90651936 15 := by
  exact orbit_scalarBits h1 h0 h2 (orbit_dataBits h1 h0 h2 h3 (plus h1 (orbit_detBits h1 h1
      (plus (plus (plus (plus h2 h2) (constant N 1)) (constant N 0)) (constant N 1)))))

theorem orbit_parameter {x0 x1 x2 : ℕ}
    (h0 : Upper N x0 2 1) (h1 : Upper N x1 6 2) (h2 : Upper N x2 3357005 13) :
    Upper N (Orbit.parameter x0 x1 x2) 90651936 15 := by
  exact orbit_phaseBits h0 h0 (orbit_width h0 h1) (orbit_inputWidth h0 h1 h2)

theorem orbit_feeBits {x0 x1 : ℕ}
    (h0 : Upper N x0 90651936 15) (h1 : Upper N x1 2 1) :
    Upper N (Orbit.feeBits x0 x1) 543911622 16 := by
  exact times (plus (plus (times h0 (constant N 2)) (plus (constant N 2) h0)) (constant N 1)) h1

theorem orbit_intervalBits {x0 x1 : ℕ}
    (h0 : Upper N x0 90651936 15) (h1 : Upper N x1 2 1) :
    Upper N (Orbit.intervalBits x0 x1) 543911630 16 := by
  exact plus (plus (constant N 0) (plus (plus (plus (plus (constant N 1) (orbit_feeBits h0 h1))
      (times (constant N 1) h1)) h1) (times (constant N 1) h1))) (constant N 1)

theorem orbit_inverseBits {x0 x1 : ℕ}
    (h0 : Upper N x0 90651936 15) (h1 : Upper N x1 2 1) :
    Upper N (Orbit.inverseBits x0 x1) 362607747 16 := by
  exact plus h0 (plus (plus (plus h1 (constant N 0)) (constant N 1)) (plus h0 (times h0 h1)))

theorem orbit_blockBits {x0 x1 : ℕ}
    (h0 : Upper N x0 90651936 15) (h1 : Upper N x1 2 1) :
    Upper N (Orbit.blockBits x0 x1) 1087823244 16 := by
  exact plus (orbit_inverseBits h0 h1) (plus (constant N 1) (plus (plus (plus (plus h0 (plus
      (orbit_feeBits h0 h1) h0)) (constant N 1)) (constant N 0)) (constant N 1)))

theorem orbit_recoveryBits {x0 x1 : ℕ}
    (h0 : Upper N x0 90651936 15) (h1 : Upper N x1 2 1) :
    Upper N (Orbit.recoveryBits x0 x1) 725215496 16 := by
  exact plus (plus (constant N 2) h0) (plus (orbit_feeBits h0 h1) h0)

theorem orbit_waitingBits {x0 x1 : ℕ}
    (h0 : Upper N x0 90651936 15) (h1 : Upper N x1 2 1) :
    Upper N (Orbit.waitingBits x0 x1) 2356950381 16 := by
  exact plus (plus (plus (plus (plus (plus (plus (plus (constant N 0) (plus h1 (plus (plus
      (constant N 0) (orbit_intervalBits h0 h1)) (constant N 1)))) (constant N 1)) h1) (constant
      N 1)) (plus (orbit_blockBits h0 h1) h1)) (constant N 1)) (orbit_recoveryBits h0 h1))
      (constant N 1)

theorem orbit_exponentBits {x0 x1 x2 x3 x4 : ℕ}
    (h0 : Upper N x0 2 1) (h1 : Upper N x1 16 3) (h2 : Upper N x2 3357023 13) (h3 : Upper N x3
    90651936 15) (h4 : Upper N x4 2356950381 16) :
    Upper N (Orbit.exponentBits x0 x1 x2 x3 x4) 2450959365 16 := by
  exact plus (plus (plus (plus (constant N 1) h3) (constant N 1)) (plus (plus h0 (plus (plus
      (plus (plus h0 h1) h4) h2) (constant N 1))) (constant N 1))) (constant N 1)

theorem orbit_timeBits {x0 x1 x2 x3 x4 x5 x6 : ℕ}
    (h0 : Upper N x0 2 1) (h1 : Upper N x1 72 4) (h2 : Upper N x2 4 1) (h3 : Upper N x3 90651936
    15) (h4 : Upper N x4 16 3) (h5 : Upper N x5 3357023 13) (h6 : Upper N x6 90651936 15) :
    Upper N (Orbit.timeBits x0 x1 x2 x3 x4 x5 x6) 4807909979 16 := by
  have u0 := orbit_waitingBits h3 h0
  exact plus (plus (plus (plus h0 u0) (constant N 1)) (plus h2 (plus (plus h0 (times h1
      (constant N 2))) (plus (plus (plus (plus (plus (constant N 1) (orbit_exponentBits h0 h4 h5
      h6 u0)) (constant N 2)) (constant N 1)) (plus h0 h1)) (constant N 1))))) (constant N 1)

theorem orbit_stageBits {x0 x1 x2 : ℕ}
    (h0 : Upper N x0 2 1) (h1 : Upper N x1 6 2) (h2 : Upper N x2 3357005 13) :
    Upper N (Orbit.stageBits x0 x1 x2) 4807909979 16 := by
  exact orbit_timeBits h0 (orbit_powered_2 h0 (orbit_width h0 h1) (times (constant N 2) h0))
      (times (constant N 2) h0) (orbit_parameter h0 h1 h2) (orbit_width h0 h1) (orbit_inputWidth
      h0 h1 h2) (orbit_parameter h0 h1 h2)

theorem orbit_polynomial {x0 x1 x2 : ℕ}
    (h0 : Upper N x0 2 1) (h1 : Upper N x1 6 2) (h2 : Upper N x2 3357005 13) :
    Upper N (Orbit.polynomial x0 x1 x2) 9615819966 17 := by
  exact times (plus (constant N 1) (plus (plus (constant N 0) (plus h0 (orbit_stageBits h0 h1
      h2))) (constant N 1))) h0

end WilliamsSSE.Paper.ShortLag.Majorant
