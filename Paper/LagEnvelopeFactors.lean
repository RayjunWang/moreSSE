import Paper.LagEnvelopeSigns

/-! # Lag exponent bounds for the uniform delay for path factors -/
set_option autoImplicit false
namespace WilliamsSSE.Paper.ShortLag.Majorant
variable {N : ℕ}

theorem orbit_rangeCost_2 {x0 x1 x2 x3 : ℕ}
    (h0 : Upper N x0 2 1) (h1 : Upper N x1 6 2) (h2 : Upper N x2 1751207019675766 30) (h3 :
    Upper N x3 2 1) :
    Upper N (Orbit.rangeCost x0 x1 x2 x3) 1751207019675784 30 := by
  exact plus h0 (plus (orbit_powered h0 h1 h3) h2)

theorem orbit_inputWidth_2 {x0 x1 x2 : ℕ}
    (h0 : Upper N x0 2 1) (h1 : Upper N x1 6 2) (h2 : Upper N x2 1751207019675766 30) :
    Upper N (Orbit.inputWidth x0 x1 x2) 1751207019675784 30 := by
  exact orbit_rangeCost_2 h0 h1 h2 h0

theorem orbit_dataBits_2 {x0 x1 x2 x3 x4 : ℕ}
    (h0 : Upper N x0 2 1) (h1 : Upper N x1 2 1) (h2 : Upper N x2 16 3) (h3 : Upper N x3
    1751207019675784 30) (h4 : Upper N x4 78 4) :
    Upper N (Orbit.dataBits x0 x1 x2 x3 x4) 1751207019676186 30 := by
  have u0 := plus (times (plus (plus (constant N 0) (plus h1 (plus h0 h2))) (constant N 1))
      (times (constant N 2) h1)) h3
  have u1 := times (plus (plus (constant N 0) (plus h0 h2)) (constant N 1)) (times (constant N
      2) h1)
  exact plus (plus (plus (plus (constant N 0) (plus (plus h0 u1) h4)) (constant N 1)) (plus
      (plus h0 u1) (plus h1 (plus (plus h0 h4) u0)))) (constant N 1)

theorem orbit_radBits_6 {x0 x1 : ℕ}
    (h0 : Upper N x0 2 1) (h1 : Upper N x1 1751207019676186 30) :
    Upper N (Orbit.radBits x0 x1) 1751207019676189 30 := by
  exact plus (plus (constant N 0) (plus h0 h1)) (constant N 1)

theorem orbit_rangeBits_4 {x0 x1 : ℕ}
    (h0 : Upper N x0 2 1) (h1 : Upper N x1 1751207019676186 30) :
    Upper N (Orbit.rangeBits x0 x1) 5253621059028567 31 := by
  exact plus (times (orbit_radBits_6 h0 h1) h0) (orbit_radBits_6 h0 h1)

theorem orbit_radBits_7 {x0 x1 : ℕ}
    (h0 : Upper N x0 2 1) (h1 : Upper N x1 3502414039352373 30) :
    Upper N (Orbit.radBits x0 x1) 3502414039352376 30 := by
  exact plus (plus (constant N 0) (plus h0 h1)) (constant N 1)

theorem orbit_rangeBits_5 {x0 x1 : ℕ}
    (h0 : Upper N x0 2 1) (h1 : Upper N x1 3502414039352373 30) :
    Upper N (Orbit.rangeBits x0 x1) 10507242118057128 31 := by
  exact plus (times (orbit_radBits_7 h0 h1) h0) (orbit_radBits_7 h0 h1)

theorem orbit_detBits_3 {x0 x1 x2 : ℕ}
    (h0 : Upper N x0 2 1) (h1 : Upper N x1 3 1) (h2 : Upper N x2 3502414039352373 30) :
    Upper N (Orbit.detBits x0 x1 x2) 10507242118057134 31 := by
  exact plus (times h1 h1) (times (plus h0 h2) h1)

theorem orbit_radBits_8 {x0 x1 : ℕ}
    (h0 : Upper N x0 2 1) (h1 : Upper N x1 10507242118057134 31) :
    Upper N (Orbit.radBits x0 x1) 10507242118057137 31 := by
  exact plus (plus (constant N 0) (plus h0 h1)) (constant N 1)

theorem orbit_rangeBits_6 {x0 x1 : ℕ}
    (h0 : Upper N x0 2 1) (h1 : Upper N x1 10507242118057134 31) :
    Upper N (Orbit.rangeBits x0 x1) 31521726354171411 32 := by
  exact plus (times (orbit_radBits_8 h0 h1) h0) (orbit_radBits_8 h0 h1)

theorem orbit_recordBits_2 {x0 x1 x2 : ℕ}
    (h0 : Upper N x0 2 1) (h1 : Upper N x1 2 1) (h2 : Upper N x2 1751207019676186 30) :
    Upper N (Orbit.recordBits x0 x1 x2) 47282589531257110 32 := by
  exact plus (plus (plus (plus (plus (plus (constant N 1) (orbit_rangeBits_4 h0 h2)) (constant N
      1)) (orbit_rangeBits_5 h0 (plus (plus h2 h2) (constant N 1)))) (constant N 1))
      (orbit_rangeBits_6 h0 (orbit_detBits_3 h0 (plus h1 (constant N 1)) (plus (plus h2 h2)
      (constant N 1))))) (constant N 1)

theorem orbit_scalarBits_2 {x0 x1 x2 x3 : ℕ}
    (h0 : Upper N x0 2 1) (h1 : Upper N x1 2 1) (h2 : Upper N x2 16 3) (h3 : Upper N x3
    1751207019676186 30) :
    Upper N (Orbit.scalarBits x0 x1 x2 x3) 47282589531258483 32 := by
  exact plus (plus (plus (plus (orbit_recordBits_2 h0 h1 h3) (orbit_specBits h0 h1 h2))
      (constant N 1)) (orbit_radBits_5 h1 h2)) (constant N 1)

theorem orbit_phaseBits_2 {x0 x1 x2 x3 : ℕ}
    (h0 : Upper N x0 2 1) (h1 : Upper N x1 2 1) (h2 : Upper N x2 16 3) (h3 : Upper N x3
    1751207019675784 30) :
    Upper N (Orbit.phaseBits x0 x1 x2 x3) 47282589531258483 32 := by
  exact orbit_scalarBits_2 h1 h0 h2 (orbit_dataBits_2 h1 h0 h2 h3 (plus h1 (orbit_detBits h1 h1
      (plus (plus (plus (plus h2 h2) (constant N 1)) (constant N 0)) (constant N 1)))))

theorem orbit_parameter_2 {x0 x1 x2 : ℕ}
    (h0 : Upper N x0 2 1) (h1 : Upper N x1 6 2) (h2 : Upper N x2 1751207019675766 30) :
    Upper N (Orbit.parameter x0 x1 x2) 47282589531258483 32 := by
  exact orbit_phaseBits_2 h0 h0 (orbit_width h0 h1) (orbit_inputWidth_2 h0 h1 h2)

theorem orbit_feeBits_2 {x0 x1 : ℕ}
    (h0 : Upper N x0 47282589531258483 32) (h1 : Upper N x1 2 1) :
    Upper N (Orbit.feeBits x0 x1) 283695537187550904 33 := by
  exact times (plus (plus (times h0 (constant N 2)) (plus (constant N 2) h0)) (constant N 1)) h1

theorem orbit_intervalBits_2 {x0 x1 : ℕ}
    (h0 : Upper N x0 47282589531258483 32) (h1 : Upper N x1 2 1) :
    Upper N (Orbit.intervalBits x0 x1) 283695537187550912 33 := by
  exact plus (plus (constant N 0) (plus (plus (plus (plus (constant N 1) (orbit_feeBits_2 h0
      h1)) (times (constant N 1) h1)) h1) (times (constant N 1) h1))) (constant N 1)

theorem orbit_inverseBits_2 {x0 x1 : ℕ}
    (h0 : Upper N x0 47282589531258483 32) (h1 : Upper N x1 2 1) :
    Upper N (Orbit.inverseBits x0 x1) 189130358125033935 33 := by
  exact plus h0 (plus (plus (plus h1 (constant N 0)) (constant N 1)) (plus h0 (times h0 h1)))

theorem orbit_blockBits_2 {x0 x1 : ℕ}
    (h0 : Upper N x0 47282589531258483 32) (h1 : Upper N x1 2 1) :
    Upper N (Orbit.blockBits x0 x1) 567391074375101808 33 := by
  exact plus (orbit_inverseBits_2 h0 h1) (plus (constant N 1) (plus (plus (plus (plus h0 (plus
      (orbit_feeBits_2 h0 h1) h0)) (constant N 1)) (constant N 0)) (constant N 1)))

theorem orbit_recoveryBits_2 {x0 x1 : ℕ}
    (h0 : Upper N x0 47282589531258483 32) (h1 : Upper N x1 2 1) :
    Upper N (Orbit.recoveryBits x0 x1) 378260716250067872 33 := by
  exact plus (plus (constant N 2) h0) (plus (orbit_feeBits_2 h0 h1) h0)

theorem orbit_waitingBits_2 {x0 x1 : ℕ}
    (h0 : Upper N x0 47282589531258483 32) (h1 : Upper N x1 2 1) :
    Upper N (Orbit.waitingBits x0 x1) 1229347327812720603 33 := by
  exact plus (plus (plus (plus (plus (plus (plus (plus (constant N 0) (plus h1 (plus (plus
      (constant N 0) (orbit_intervalBits_2 h0 h1)) (constant N 1)))) (constant N 1)) h1)
      (constant N 1)) (plus (orbit_blockBits_2 h0 h1) h1)) (constant N 1)) (orbit_recoveryBits_2
      h0 h1)) (constant N 1)

theorem orbit_exponentBits_2 {x0 x1 x2 x3 x4 : ℕ}
    (h0 : Upper N x0 2 1) (h1 : Upper N x1 16 3) (h2 : Upper N x2 1751207019675784 30) (h3 :
    Upper N x3 47282589531258483 32) (h4 : Upper N x4 1229347327812720603 33) :
    Upper N (Orbit.exponentBits x0 x1 x2 x3 x4) 1278381124363654895 33 := by
  exact plus (plus (plus (plus (constant N 1) h3) (constant N 1)) (plus (plus h0 (plus (plus
      (plus (plus h0 h1) h4) h2) (constant N 1))) (constant N 1))) (constant N 1)

theorem orbit_timeBits_2 {x0 x1 x2 x3 x4 x5 x6 : ℕ}
    (h0 : Upper N x0 2 1) (h1 : Upper N x1 72 4) (h2 : Upper N x2 4 1) (h3 : Upper N x3
    47282589531258483 32) (h4 : Upper N x4 16 3) (h5 : Upper N x5 1751207019675784 30) (h6 :
    Upper N x6 47282589531258483 32) :
    Upper N (Orbit.timeBits x0 x1 x2 x3 x4 x5 x6) 2507728452176375731 33 := by
  have u0 := orbit_waitingBits_2 h3 h0
  exact plus (plus (plus (plus h0 u0) (constant N 1)) (plus h2 (plus (plus h0 (times h1
      (constant N 2))) (plus (plus (plus (plus (plus (constant N 1) (orbit_exponentBits_2 h0 h4
      h5 h6 u0)) (constant N 2)) (constant N 1)) (plus h0 h1)) (constant N 1))))) (constant N 1)

theorem orbit_stageBits_2 {x0 x1 x2 : ℕ}
    (h0 : Upper N x0 2 1) (h1 : Upper N x1 6 2) (h2 : Upper N x2 1751207019675766 30) :
    Upper N (Orbit.stageBits x0 x1 x2) 2507728452176375731 33 := by
  exact orbit_timeBits_2 h0 (orbit_powered_2 h0 (orbit_width h0 h1) (times (constant N 2) h0))
      (times (constant N 2) h0) (orbit_parameter_2 h0 h1 h2) (orbit_width h0 h1)
      (orbit_inputWidth_2 h0 h1 h2) (orbit_parameter_2 h0 h1 h2)

theorem orbit_polynomial_2 {x0 x1 x2 : ℕ}
    (h0 : Upper N x0 2 1) (h1 : Upper N x1 6 2) (h2 : Upper N x2 1751207019675766 30) :
    Upper N (Orbit.polynomial x0 x1 x2) 5015456904352751470 34 := by
  exact times (plus (constant N 1) (plus (plus (constant N 0) (plus h0 (orbit_stageBits_2 h0 h1
      h2))) (constant N 1))) h0

end WilliamsSSE.Paper.ShortLag.Majorant
