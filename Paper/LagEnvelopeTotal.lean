import Paper.LagEnvelopeFactors

/-! # Lag exponent bounds for the combined lag and the two deletion steps -/
set_option autoImplicit false
namespace WilliamsSSE.Paper.ShortLag.Majorant
variable {N : ℕ}

theorem corner_elapsedBits {x0 x1 x2 x3 x4 x5 x6 x7 : ℕ}
    (h0 : Upper N x0 2 1) (h1 : Upper N x1 4 2) (h2 : Upper N x2 6 2) (h3 : Upper N x3 979 5)
    (h4 : Upper N x4 1751207019674783 30) (h5 : Upper N x5 2399571016198 25) (h6 : Upper N x6
    3015 7) (h7 : Upper N x7 3353006 13) :
    Upper N (Corner.elapsedBits x0 x1 x2 x3 x4 x5 x6 x7) 5015459313539587636 34 := by
  exact plus (plus (orbit_polynomial h0 h2 (plus h1 (plus (plus (plus h6 h7) (constant N 1))
      h3))) (plus (plus (plus h5 (constant N 0)) (constant N 1)) (orbit_polynomial_2 h0 h2 (plus
      h1 (plus h4 h3))))) (constant N 1)

theorem corner_durationBits {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 : ℕ}
    (h0 : Upper N x0 2 1) (h1 : Upper N x1 4 2) (h2 : Upper N x2 4 2) (h3 : Upper N x3 4 2) (h4
    : Upper N x4 4045 7) (h5 : Upper N x5 3015 7) (h6 : Upper N x6 202 5) (h7 : Upper N x7
    113518 9) (h8 : Upper N x8 6 2) (h9 : Upper N x9 979 5) (h10 : Upper N x10 72967 9) (h11 :
    Upper N x11 271644 9) (h12 : Upper N x12 43570 9) (h13 : Upper N x13 1 1) (h14 : Upper N x14
    83235 9) (h15 : Upper N x15 5 2) :
    Upper N (Corner.durationBits x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15)
      5015459313539587636 34 := by
  have u0 := corner_allowance h2 h3 h11 h12 h6
  have u1 := corner_roomBits h2 h3 h11 h12
  have u2 := corner_liftBits h1 h2 h4 h5 h7 (corner_frameBits h2 h3 u0 h13 u1) h15
  exact corner_elapsedBits h0 h1 h8 h9 u2 (corner_pathBits h2 h3 u0 h14) h5
      (corner_precisionBits h1 h15 h4 h5 h10 h14)

theorem corner_timeBits {x0 x1 x2 : ℕ}
    (h0 : Upper N x0 4 2) (h1 : Upper N x1 4 2) (h2 : Upper N x2 14997318329 19) :
    Upper N (Corner.timeBits x0 x1 x2) 1214782784819 25 := by
  exact plus h0 (plus (plus h1 h2) (plus (plus (plus (constant N 1) (forms_tupleBits h0 h1 h2))
      (constant N 0)) (constant N 1)))

theorem corner_costBits {x0 x1 x2 x3 x4 : ℕ}
    (h0 : Upper N x0 4 2) (h1 : Upper N x1 4 2) (h2 : Upper N x2 14997318329 19) (h3 : Upper N
    x3 83235 9) (h4 : Upper N x4 5 2) :
    Upper N (Corner.costBits x0 x1 x2 x3 x4) 1214782868061 25 := by
  exact plus (plus (plus h3 (constant N 0)) (constant N 1)) (plus (plus (constant N 1) h4)
      (corner_timeBits h0 h1 h2))

theorem corner_seBits {x0 x1 x2 x3 : ℕ}
    (h0 : Upper N x0 6 2) (h1 : Upper N x1 5 2) (h2 : Upper N x2 1214782868061 25) (h3 : Upper N
    x3 5015459313539587636 34) :
    Upper N (Corner.seBits x0 x1 x2 x3) 10030921056644911417 34 := by
  have u0 := plus (plus (plus (plus (plus (plus h1 h2) (constant N 1)) h3) (constant N 1))
      (constant N 0)) (constant N 1)
  exact plus h0 (plus (plus u0 u0) (constant N 1))

theorem corner_lagBits {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 : ℕ}
    (h0 : Upper N x0 2 1) (h1 : Upper N x1 4 2) (h2 : Upper N x2 4 2) (h3 : Upper N x3 4 2) (h4
    : Upper N x4 4045 7) (h5 : Upper N x5 3015 7) (h6 : Upper N x6 202 5) (h7 : Upper N x7
    113518 9) (h8 : Upper N x8 6 2) (h9 : Upper N x9 979 5) (h10 : Upper N x10 72967 9) (h11 :
    Upper N x11 271644 9) (h12 : Upper N x12 43570 9) (h13 : Upper N x13 1 1) (h14 : Upper N x14
    83235 9) (h15 : Upper N x15 5 2) (h16 : Upper N x16 6 2) (h17 : Upper N x17 5 2) :
    Upper N (Corner.lagBits x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17)
      10030921056644911417 34 := by
  have u0 := corner_allowance h2 h3 h11 h12 h6
  have u1 := corner_durationBits h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15
  exact corner_seBits h16 h17 (corner_costBits h2 h3 u0 h14 h15) u1

theorem stableOrder_logicalBits {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 : ℕ}
    (h0 : Upper N x0 2 1) (h1 : Upper N x1 1 1) (h2 : Upper N x2 1 1) (h3 : Upper N x3 4 2) (h4
    : Upper N x4 4 2) (h5 : Upper N x5 4 2) (h6 : Upper N x6 4045 7) (h7 : Upper N x7 3015 7)
    (h8 : Upper N x8 202 5) (h9 : Upper N x9 6 2) (h10 : Upper N x10 979 5) (h11 : Upper N x11 6
    2) (h12 : Upper N x12 5 2) :
    Upper N (StableOrder.logicalBits x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12)
      10030921056644911417 34 := by
  exact corner_lagBits h0 h3 h4 h5 h6 h7 h8 (stableOrder_sectionBits h3 h4 h6) h9 h10
      (stableOrder_coverBits h3 h6) (stableOrder_qTableBits h3 h4 h6) (stableOrder_imageBits_2
      h3 h4 h6 h7) h2 (plus h2 (comparisons_stateBits h1)) (plus h3 (constant N 1)) h11 h12

theorem stableOrder_rawBits {x0 x1 x2 x3 x4 x5 x6 x7 : ℕ}
    (h0 : Upper N x0 2 1) (h1 : Upper N x1 1 1) (h2 : Upper N x2 1 1) (h3 : Upper N x3 4 2) (h4
    : Upper N x4 4 2) (h5 : Upper N x5 4 2) (h6 : Upper N x6 6 2) (h7 : Upper N x7 6 2) :
    Upper N (StableOrder.rawBits x0 x1 x2 x3 x4 x5 x6 x7) 10030921056644911417 34 := by
  exact stableOrder_logicalBits h0 h1 h2 h3 h4 h5 (stableOrder_tableBits h0 h3 h6)
      (stableOrder_idBits h0 h3 h6) (stableOrder_minorBits h0 h6) h6 (stableOrder_readBits h0 h3
      h6) h7 (plus (times h0 h0) (constant N 1))

theorem shortLag_liveBits {x0 x1 : ℕ}
    (h0 : Upper N x0 1 1) (h1 : Upper N x1 6 2) :
    Upper N (ShortLag.liveBits x0 x1) 10030921056644911417 34 := by
  exact stableOrder_rawBits (plus h0 h0) h0 h0 (times (plus h0 h0) (plus h0 h0)) (times (plus h0
      h0) (plus h0 h0)) (times (plus h0 h0) (plus h0 h0)) h1 (shortLag_periodBits h0)

theorem shortLag_bits {x0 x1 : ℕ}
    (h0 : Upper N x0 1 1) (h1 : Upper N x1 1 1) :
    Upper N (ShortLag.bits x0 x1) 10030921056644911421 34 := by
  exact plus (plus h0 (plus (plus (shortLag_liveBits h0 (shortLag_trimBits h0 h1)) h0) (constant
      N 1))) (constant N 1)

theorem shortLag_polynomial {x0 : ℕ}
    (h0 : Upper N x0 1 1) :
    Upper N (ShortLag.polynomial x0) 10030921056644911421 34 := by
  exact shortLag_bits h0 h0

end WilliamsSSE.Paper.ShortLag.Majorant
