import Paper.LagEnvelopeFrames

/-! # Lag exponent bounds for the lifting and approximation -/
set_option autoImplicit false
namespace WilliamsSSE.Paper.ShortLag.Majorant
variable {N : ℕ}

theorem corner_mulBits_2 {x0 x1 x2 x3 : ℕ}
    (h0 : Upper N x0 4 2) (h1 : Upper N x1 4045 7) (h2 : Upper N x2 3015 7) (h3 : Upper N x3
    109450438712062 28) :
    Upper N (Corner.mulBits x0 x1 x2 x3) 109450438719130 28 := by
  exact plus h0 (plus h3 (plus h0 (plus h2 h1)))

theorem corner_mulBits_3 {x0 x1 x2 x3 : ℕ}
    (h0 : Upper N x0 4 2) (h1 : Upper N x1 4045 7) (h2 : Upper N x2 109450438719130 28) (h3 :
    Upper N x3 3015 7) :
    Upper N (Corner.mulBits x0 x1 x2 x3) 109450438726198 28 := by
  exact plus h0 (plus h3 (plus h0 (plus h2 h1)))

theorem corner_projectBits {x0 x1 x2 x3 x4 x5 : ℕ}
    (h0 : Upper N x0 4 2) (h1 : Upper N x1 4 2) (h2 : Upper N x2 4045 7) (h3 : Upper N x3 3015
    7) (h4 : Upper N x4 113518 9) (h5 : Upper N x5 109450438598540 28) :
    Upper N (Corner.projectBits x0 x1 x2 x3 x4 x5) 109450438726198 28 := by
  exact corner_mulBits_3 h0 h2 (corner_mulBits_2 h0 h2 h3 (plus h1 (plus h5 h4))) h3

theorem corner_mulBits_4 {x0 x1 x2 x3 : ℕ}
    (h0 : Upper N x0 4 2) (h1 : Upper N x1 4045 7) (h2 : Upper N x2 109450438726198 28) (h3 :
    Upper N x3 109450438726198 28) :
    Upper N (Corner.mulBits x0 x1 x2 x3) 218900877456449 28 := by
  exact plus h0 (plus h3 (plus h0 (plus h2 h1)))

theorem corner_mulBits_5 {x0 x1 x2 x3 : ℕ}
    (h0 : Upper N x0 4 2) (h1 : Upper N x1 4045 7) (h2 : Upper N x2 218900877459465 28) (h3 :
    Upper N x3 0 0) :
    Upper N (Corner.mulBits x0 x1 x2 x3) 218900877463518 28 := by
  exact plus h0 (plus h3 (plus h0 (plus h2 h1)))

theorem corner_layerBits {x0 x1 x2 x3 : ℕ}
    (h0 : Upper N x0 4 2) (h1 : Upper N x1 4045 7) (h2 : Upper N x2 3015 7) (h3 : Upper N x3
    109450438726198 28) :
    Upper N (Corner.layerBits x0 x1 x2 x3) 328351316189717 28 := by
  exact plus (plus h3 (corner_mulBits_5 h0 h1 (plus (plus (corner_mulBits_4 h0 h1 h3 h3) h2)
      (constant N 1)) (constant N 0))) (constant N 1)

theorem corner_seriesBits {x0 x1 x2 x3 x4 : ℕ}
    (h0 : Upper N x0 4 2) (h1 : Upper N x1 4045 7) (h2 : Upper N x2 3015 7) (h3 : Upper N x3
    109450438726198 28) (h4 : Upper N x4 5 2) :
    Upper N (Corner.seriesBits x0 x1 x2 x3 x4) 1751207019674783 30 := by
  exact plus h3 (times h4 (corner_layerBits h0 h1 h2 h3))

theorem corner_liftBits {x0 x1 x2 x3 x4 x5 x6 : ℕ}
    (h0 : Upper N x0 4 2) (h1 : Upper N x1 4 2) (h2 : Upper N x2 4045 7) (h3 : Upper N x3 3015
    7) (h4 : Upper N x4 113518 9) (h5 : Upper N x5 109450438598540 28) (h6 : Upper N x6 5 2) :
    Upper N (Corner.liftBits x0 x1 x2 x3 x4 x5 x6) 1751207019674783 30 := by
  exact corner_seriesBits h0 h2 h3 (corner_projectBits h0 h1 h2 h3 h4 h5) (predecessor h6)

theorem forms_digitBits {x0 : ℕ}
    (h0 : Upper N x0 14997318329 19) :
    Upper N (Forms.digitBits x0) 14997318331 19 := by
  exact plus (plus (plus (constant N 1) h0) (constant N 0)) (constant N 1)

theorem forms_tupleBits {x0 x1 x2 : ℕ}
    (h0 : Upper N x0 4 2) (h1 : Upper N x1 4 2) (h2 : Upper N x2 14997318329 19) :
    Upper N (Forms.tupleBits x0 x1 x2) 1199785466480 25 := by
  exact times (forms_digitBits h2) (times (times h1 h1) (plus h0 (constant N 1)))

theorem corner_pathBits {x0 x1 x2 x3 : ℕ}
    (h0 : Upper N x0 4 2) (h1 : Upper N x1 4 2) (h2 : Upper N x2 14997318329 19) (h3 : Upper N
    x3 83235 9) :
    Upper N (Corner.pathBits x0 x1 x2 x3) 2399571016198 25 := by
  exact plus (plus (forms_tupleBits h0 h1 h2) (plus h3 (plus (plus (plus (constant N 1)
      (forms_tupleBits h0 h1 h2)) (constant N 0)) (constant N 1)))) (constant N 1)

theorem corner_mulBits_6 {x0 x1 x2 x3 : ℕ}
    (h0 : Upper N x0 4 2) (h1 : Upper N x1 4045 7) (h2 : Upper N x2 3015 7) (h3 : Upper N x3
    458072 11) :
    Upper N (Corner.mulBits x0 x1 x2 x3) 465140 11 := by
  exact plus h0 (plus h3 (plus h0 (plus h2 h1)))

theorem corner_mulBits_7 {x0 x1 x2 x3 : ℕ}
    (h0 : Upper N x0 4 2) (h1 : Upper N x1 4045 7) (h2 : Upper N x2 465140 11) (h3 : Upper N x3
    3015 7) :
    Upper N (Corner.mulBits x0 x1 x2 x3) 472208 11 := by
  exact plus h0 (plus h3 (plus h0 (plus h2 h1)))

theorem corner_capBits {x0 x1 x2 x3 x4 : ℕ}
    (h0 : Upper N x0 4 2) (h1 : Upper N x1 5 2) (h2 : Upper N x2 4045 7) (h3 : Upper N x3 3015
    7) (h4 : Upper N x4 72967 9) :
    Upper N (Corner.capBits x0 x1 x2 x3 x4) 472212 11 := by
  have u0 := plus h4 (times (plus (plus (constant N 0) (plus (plus (plus h0 h0) h4) h2))
      (constant N 1)) h1)
  exact plus h0 (corner_mulBits_7 h0 h2 (corner_mulBits_6 h0 h2 h3 u0) h3)

theorem corner_precisionBits {x0 x1 x2 x3 x4 x5 : ℕ}
    (h0 : Upper N x0 4 2) (h1 : Upper N x1 5 2) (h2 : Upper N x2 4045 7) (h3 : Upper N x3 3015
    7) (h4 : Upper N x4 72967 9) (h5 : Upper N x5 83235 9) :
    Upper N (Corner.precisionBits x0 x1 x2 x3 x4 x5) 3353006 13 := by
  have u0 := plus h1 (plus h0 (plus h5 (corner_capBits h0 h1 h2 h3 h4)))
  exact plus u0 (times (plus (plus (constant N 0) (plus (plus (plus h0 h0) u0) h2)) (constant N
      1)) h1)

end WilliamsSSE.Paper.ShortLag.Majorant
