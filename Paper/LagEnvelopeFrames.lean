import Paper.LagEnvelopeGraph

/-! # Lag exponent bounds for the integral transport -/
set_option autoImplicit false
namespace WilliamsSSE.Paper.ShortLag.Majorant
variable {N : ℕ}

theorem pivot_inverseBits_4 {x0 x1 : ℕ}
    (h0 : Upper N x0 80 6) (h1 : Upper N x1 14997318330 19) :
    Upper N (Pivot.inverseBits x0 x1) 1199785472960 25 := by
  exact plus h0 (plus h0 (times (plus h0 h1) h0))

theorem frames_kernelBits {x0 x1 : ℕ}
    (h0 : Upper N x0 80 6) (h1 : Upper N x1 14997318330 19) :
    Upper N (Frames.kernelBits x0 x1) 1214782791371 25 := by
  exact plus (plus h0 (plus (pivot_inverseBits_4 h0 h1) h1)) (constant N 1)

theorem frames_choiceBits {x0 x1 x2 x3 : ℕ}
    (h0 : Upper N x0 80 6) (h1 : Upper N x1 16 4) (h2 : Upper N x2 4 2) (h3 : Upper N x3
    14997318330 19) :
    Upper N (Frames.choiceBits x0 x1 x2 x3) 1214782791391 25 := by
  exact plus h1 (plus (frames_kernelBits h0 h3) h2)

theorem frames_matrixBits {x0 x1 x2 : ℕ}
    (h0 : Upper N x0 5 2) (h1 : Upper N x1 4 2) (h2 : Upper N x2 14997318329 19) :
    Upper N (Frames.matrixBits x0 x1 x2) 1214782791391 25 := by
  exact frames_choiceBits (times h0 (times h1 h1)) (times h1 h1) h1 (plus h2 (constant N 1))

theorem frames_denominatorBits {x0 x1 x2 : ℕ}
    (h0 : Upper N x0 5 2) (h1 : Upper N x1 4 2) (h2 : Upper N x2 14997318329 19) :
    Upper N (Frames.denominatorBits x0 x1 x2) 4859131165580 27 := by
  exact times (plus h1 (frames_matrixBits h0 h1 h2)) h1

theorem frames_budget {x0 x1 x2 : ℕ}
    (h0 : Upper N x0 5 2) (h1 : Upper N x1 4 2) (h2 : Upper N x2 14997318329 19) :
    Upper N (Frames.budget x0 x1 x2) 6073913956971 27 := by
  exact plus (frames_matrixBits h0 h1 h2) (frames_denominatorBits h0 h1 h2)

theorem frames_localBits {x0 x1 x2 : ℕ}
    (h0 : Upper N x0 5 2) (h1 : Upper N x1 4 2) (h2 : Upper N x2 14997318329 19) :
    Upper N (Frames.localBits x0 x1 x2) 12162825232279 27 := by
  exact plus h1 (plus (plus h1 (plus (frames_budget h0 h1 h2) h2)) (frames_budget h0 h1 h2))

theorem frames_endBits {x0 x1 x2 x3 : ℕ}
    (h0 : Upper N x0 5 2) (h1 : Upper N x1 4 2) (h2 : Upper N x2 14997318329 19) (h3 : Upper N
    x3 1 1) :
    Upper N (Frames.endBits x0 x1 x2 x3) 18236739189258 28 := by
  exact plus h1 (plus (frames_budget h0 h1 h2) (times (plus h1 (frames_localBits h0 h1 h2)) h3))

theorem frames_correctedBits {x0 x1 x2 : ℕ}
    (h0 : Upper N x0 4 2) (h1 : Upper N x1 12162825232279 27) (h2 : Upper N x2 1 1) :
    Upper N (Frames.correctedBits x0 x1 x2) 36488475696853 28 := by
  exact plus h0 (plus (plus h0 (plus (times (plus h0 h1) h2) h1)) (times (plus h0 h1) h2))

theorem frames_cycleBits {x0 x1 x2 x3 : ℕ}
    (h0 : Upper N x0 5 2) (h1 : Upper N x1 4 2) (h2 : Upper N x2 14997318329 19) (h3 : Upper N
    x3 1 1) :
    Upper N (Frames.cycleBits x0 x1 x2 x3) 36488475696853 28 := by
  exact frames_correctedBits h1 (frames_localBits h0 h1 h2) h3

theorem corner_price {x0 x1 x2 x3 : ℕ}
    (h0 : Upper N x0 4 2) (h1 : Upper N x1 630446 9) (h2 : Upper N x2 630446 9) (h3 : Upper N x3
    18236739189258 28) :
    Upper N (Corner.price x0 x1 x2 x3) 18236743602417 28 := by
  exact plus h0 (plus (plus h0 (plus (forms_capBits h0 h1) h3)) h2)

theorem corner_price_2 {x0 x1 x2 x3 : ℕ}
    (h0 : Upper N x0 4 2) (h1 : Upper N x1 630446 9) (h2 : Upper N x2 630446 9) (h3 : Upper N x3
    36488475696853 28) :
    Upper N (Corner.price x0 x1 x2 x3) 36488480110012 28 := by
  exact plus h0 (plus (plus h0 (plus (forms_capBits h0 h1) h3)) h2)

theorem corner_frameBits {x0 x1 x2 x3 x4 : ℕ}
    (h0 : Upper N x0 4 2) (h1 : Upper N x1 4 2) (h2 : Upper N x2 14997318329 19) (h3 : Upper N
    x3 1 1) (h4 : Upper N x4 630446 9) :
    Upper N (Corner.frameBits x0 x1 x2 x3 x4) 109450438598540 28 := by
  have u0 := frames_endBits (plus h0 (constant N 1)) h1 h2 h3
  have u1 := frames_cycleBits (plus h0 (constant N 1)) h1 h2 h3
  exact plus (plus (plus u0 (corner_price h1 h4 h4 u0)) u1) (corner_price_2 h1 h4 h4 u1)

end WilliamsSSE.Paper.ShortLag.Majorant
