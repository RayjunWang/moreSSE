import Paper.LagEnvelope

/-! # Lag exponent bounds for the order and projection -/
set_option autoImplicit false
namespace WilliamsSSE.Paper.ShortLag.Majorant
variable {N : ℕ}

theorem stableOrder_powerBits {x0 x1 x2 : ℕ}
    (h0 : Upper N x0 1 1) (h1 : Upper N x1 1 1) (h2 : Upper N x2 2 1) :
    Upper N (StableOrder.powerBits x0 x1 x2) 6 2 := by
  exact times (plus (plus (plus h0 h1) (constant N 0)) (constant N 1)) h2

theorem shortLag_trimBits {x0 x1 : ℕ}
    (h0 : Upper N x0 1 1) (h1 : Upper N x1 1 1) :
    Upper N (ShortLag.trimBits x0 x1) 6 2 := by
  exact stableOrder_powerBits h0 h1 (plus (constant N 1) h0)

theorem shortLag_periodBits {x0 : ℕ}
    (h0 : Upper N x0 1 1) :
    Upper N (ShortLag.periodBits x0) 6 2 := by
  exact plus (times (plus h0 (constant N 1)) (plus h0 (constant N 1))) (plus h0 (constant N 1))

theorem stableOrder_powerBits_2 {x0 x1 x2 : ℕ}
    (h0 : Upper N x0 2 1) (h1 : Upper N x1 6 2) (h2 : Upper N x2 11 2) :
    Upper N (StableOrder.powerBits x0 x1 x2) 99 4 := by
  exact times (plus (plus (plus h0 h1) (constant N 0)) (constant N 1)) h2

theorem stableOrder_minorBits {x0 x1 : ℕ}
    (h0 : Upper N x0 2 1) (h1 : Upper N x1 6 2) :
    Upper N (StableOrder.minorBits x0 x1) 202 5 := by
  have u0 := plus (times h0 h0) (constant N 1)
  exact times (plus h0 (stableOrder_powerBits_2 h0 h1 (plus (plus u0 u0) (constant N 1)))) h0

theorem stableOrder_testsBits {x0 x1 : ℕ}
    (h0 : Upper N x0 2 1) (h1 : Upper N x1 6 2) :
    Upper N (StableOrder.testsBits x0 x1) 18 2 := by
  exact plus (plus (plus (plus (plus h0 h1) (plus h0 h1)) (constant N 1)) (constant N 0))
      (constant N 1)

theorem pivot_inverseBits {x0 x1 : ℕ}
    (h0 : Upper N x0 8 2) (h1 : Upper N x1 18 2) :
    Upper N (Pivot.inverseBits x0 x1) 224 4 := by
  exact plus h0 (plus h0 (times (plus h0 h1) h0))

theorem elimination_sizeBits {x0 x1 x2 x3 x4 : ℕ}
    (h0 : Upper N x0 4 2) (h1 : Upper N x1 8 2) (h2 : Upper N x2 0 0) (h3 : Upper N x3 224 4)
    (h4 : Upper N x4 18 2) :
    Upper N (Elimination.sizeBits x0 x1 x2 x3 x4) 254 4 := by
  exact plus h0 (plus h1 (plus (plus h3 h4) h2))

theorem elimination_costBits {x0 x1 x2 x3 x4 x5 : ℕ}
    (h0 : Upper N x0 4 2) (h1 : Upper N x1 8 2) (h2 : Upper N x2 18 2) (h3 : Upper N x3 0 0) (h4
    : Upper N x4 208 4) (h5 : Upper N x5 224 4) :
    Upper N (Elimination.costBits x0 x1 x2 x3 x4 x5) 463 4 := by
  exact plus (plus (plus h4 h3) (elimination_sizeBits h0 h1 h3 h5 (plus h2 h3))) (constant N 1)

theorem elimination_smallBits {x0 x1 x2 x3 : ℕ}
    (h0 : Upper N x0 4 2) (h1 : Upper N x1 8 2) (h2 : Upper N x2 18 2) (h3 : Upper N x3 0 0) :
    Upper N (Elimination.smallBits x0 x1 x2 x3) 463 4 := by
  exact elimination_costBits h0 h1 h2 h3 (times (plus h1 (plus h2 h3)) h1) (pivot_inverseBits h1
      (plus h2 h3))

theorem stableOrder_orderBits {x0 x1 : ℕ}
    (h0 : Upper N x0 2 1) (h1 : Upper N x1 6 2) :
    Upper N (StableOrder.orderBits x0 x1) 463 4 := by
  exact elimination_smallBits (times h0 h0) (plus (times h0 h0) (times h0 h0))
      (stableOrder_testsBits h0 h1) (constant N 0)

theorem stableOrder_basisBits {x0 x1 x2 : ℕ}
    (h0 : Upper N x0 2 1) (h1 : Upper N x1 4 2) (h2 : Upper N x2 6 2) :
    Upper N (StableOrder.basisBits x0 x1 x2) 669 5 := by
  exact plus h1 (plus (stableOrder_minorBits h0 h2) (stableOrder_orderBits h0 h2))

theorem stableOrder_mulBits {x0 x1 x2 : ℕ}
    (h0 : Upper N x0 2 1) (h1 : Upper N x1 669 5) (h2 : Upper N x2 669 5) :
    Upper N (StableOrder.mulBits x0 x1 x2) 1340 5 := by
  exact plus h0 (plus h1 h2)

theorem forms_gridBits {x0 x1 : ℕ}
    (h0 : Upper N x0 4 2) (h1 : Upper N x1 669 5) :
    Upper N (Forms.gridBits x0 x1) 676 5 := by
  exact plus (plus (plus (plus (constant N 1) h0) h1) (constant N 1)) (constant N 1)

theorem stableOrder_coeffBits {x0 x1 x2 : ℕ}
    (h0 : Upper N x0 4 2) (h1 : Upper N x1 669 5) (h2 : Upper N x2 1340 5) :
    Upper N (StableOrder.coeffBits x0 x1 x2) 4045 7 := by
  exact plus (plus (constant N 1) (times (forms_gridBits h0 h1) h0)) h2

theorem stableOrder_tableBits {x0 x1 x2 : ℕ}
    (h0 : Upper N x0 2 1) (h1 : Upper N x1 4 2) (h2 : Upper N x2 6 2) :
    Upper N (StableOrder.tableBits x0 x1 x2) 4045 7 := by
  exact stableOrder_coeffBits h1 (stableOrder_basisBits h0 h1 h2) (stableOrder_mulBits h0
      (stableOrder_basisBits h0 h1 h2) (stableOrder_basisBits h0 h1 h2))

theorem pivot_inverseBits_2 {x0 x1 : ℕ}
    (h0 : Upper N x0 2 1) (h1 : Upper N x1 99 4) :
    Upper N (Pivot.inverseBits x0 x1) 206 5 := by
  exact plus h0 (plus h0 (times (plus h0 h1) h0))

theorem stableOrder_powerBits_3 {x0 x1 x2 : ℕ}
    (h0 : Upper N x0 2 1) (h1 : Upper N x1 6 2) (h2 : Upper N x2 5 2) :
    Upper N (StableOrder.powerBits x0 x1 x2) 45 4 := by
  exact times (plus (plus (plus h0 h1) (constant N 0)) (constant N 1)) h2

theorem stableOrder_mulBits_2 {x0 x1 x2 : ℕ}
    (h0 : Upper N x0 2 1) (h1 : Upper N x1 45 4) (h2 : Upper N x2 206 5) :
    Upper N (StableOrder.mulBits x0 x1 x2) 253 5 := by
  exact plus h0 (plus h1 h2)

theorem stableOrder_mulBits_3 {x0 x1 x2 : ℕ}
    (h0 : Upper N x0 2 1) (h1 : Upper N x1 253 5) (h2 : Upper N x2 45 4) :
    Upper N (StableOrder.mulBits x0 x1 x2) 300 5 := by
  exact plus h0 (plus h1 h2)

theorem stableOrder_inverseBits {x0 x1 : ℕ}
    (h0 : Upper N x0 2 1) (h1 : Upper N x1 6 2) :
    Upper N (StableOrder.inverseBits x0 x1) 300 5 := by
  have u0 := plus (times h0 h0) (constant N 1)
  have u1 := pivot_inverseBits_2 h0 (stableOrder_powerBits_2 h0 h1 (plus (plus u0 u0) (constant
      N 1)))
  exact stableOrder_mulBits_3 h0 (stableOrder_mulBits_2 h0 (stableOrder_powerBits_3 h0 h1 u0)
      u1) (stableOrder_powerBits_3 h0 h1 u0)

theorem stableOrder_mulBits_4 {x0 x1 x2 : ℕ}
    (h0 : Upper N x0 2 1) (h1 : Upper N x1 6 2) (h2 : Upper N x2 300 5) :
    Upper N (StableOrder.mulBits x0 x1 x2) 308 5 := by
  exact plus h0 (plus h1 h2)

theorem stableOrder_projectionBits {x0 x1 : ℕ}
    (h0 : Upper N x0 2 1) (h1 : Upper N x1 6 2) :
    Upper N (StableOrder.projectionBits x0 x1) 308 5 := by
  exact stableOrder_mulBits_4 h0 h1 (stableOrder_inverseBits h0 h1)

theorem stableOrder_mulBits_5 {x0 x1 x2 : ℕ}
    (h0 : Upper N x0 2 1) (h1 : Upper N x1 308 5) (h2 : Upper N x2 0 0) :
    Upper N (StableOrder.mulBits x0 x1 x2) 310 5 := by
  exact plus h0 (plus h1 h2)

theorem stableOrder_coeffBits_2 {x0 x1 x2 : ℕ}
    (h0 : Upper N x0 4 2) (h1 : Upper N x1 669 5) (h2 : Upper N x2 310 5) :
    Upper N (StableOrder.coeffBits x0 x1 x2) 3015 7 := by
  exact plus (plus (constant N 1) (times (forms_gridBits h0 h1) h0)) h2

theorem stableOrder_idBits {x0 x1 x2 : ℕ}
    (h0 : Upper N x0 2 1) (h1 : Upper N x1 4 2) (h2 : Upper N x2 6 2) :
    Upper N (StableOrder.idBits x0 x1 x2) 3015 7 := by
  exact stableOrder_coeffBits_2 h1 (stableOrder_basisBits h0 h1 h2) (stableOrder_mulBits_5 h0
      (stableOrder_projectionBits h0 h2) (constant N 0))

theorem stableOrder_mulBits_6 {x0 x1 x2 : ℕ}
    (h0 : Upper N x0 2 1) (h1 : Upper N x1 308 5) (h2 : Upper N x2 669 5) :
    Upper N (StableOrder.mulBits x0 x1 x2) 979 5 := by
  exact plus h0 (plus h1 h2)

theorem stableOrder_readBits {x0 x1 x2 : ℕ}
    (h0 : Upper N x0 2 1) (h1 : Upper N x1 4 2) (h2 : Upper N x2 6 2) :
    Upper N (StableOrder.readBits x0 x1 x2) 979 5 := by
  exact stableOrder_mulBits_6 h0 (stableOrder_projectionBits h0 h2) (stableOrder_basisBits h0 h1
      h2)

end WilliamsSSE.Paper.ShortLag.Majorant
