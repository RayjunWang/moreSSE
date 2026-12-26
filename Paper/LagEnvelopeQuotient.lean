import Paper.LagEnvelopeOrder

/-! # Lag exponent bounds for the semisimple quotient and finite action -/
set_option autoImplicit false
namespace WilliamsSSE.Paper.ShortLag.Majorant
variable {N : ℕ}

theorem forms_traceBits {x0 x1 : ℕ}
    (h0 : Upper N x0 4 2) (h1 : Upper N x1 4045 7) :
    Upper N (Forms.traceBits x0 x1) 8098 7 := by
  exact plus h0 (plus h0 (plus h1 h1))

theorem stableOrder_sensorBits {x0 x1 : ℕ}
    (h0 : Upper N x0 4 2) (h1 : Upper N x1 4045 7) :
    Upper N (StableOrder.sensorBits x0 x1) 8102 7 := by
  exact plus h0 (forms_traceBits h0 h1)

theorem stableOrder_qBasisBits {x0 x1 x2 : ℕ}
    (h0 : Upper N x0 4 2) (h1 : Upper N x1 4 2) (h2 : Upper N x2 4045 7) :
    Upper N (StableOrder.qBasisBits x0 x1 x2) 8106 7 := by
  exact plus h1 (stableOrder_sensorBits h0 h2)

theorem pivot_inverseBits_3 {x0 x1 : ℕ}
    (h0 : Upper N x0 4 2) (h1 : Upper N x1 8102 7) :
    Upper N (Pivot.inverseBits x0 x1) 32432 9 := by
  exact plus h0 (plus h0 (times (plus h0 h1) h0))

theorem elimination_sizeBits_2 {x0 x1 x2 x3 x4 : ℕ}
    (h0 : Upper N x0 4 2) (h1 : Upper N x1 4 2) (h2 : Upper N x2 0 0) (h3 : Upper N x3 32432 9)
    (h4 : Upper N x4 8102 7) :
    Upper N (Elimination.sizeBits x0 x1 x2 x3 x4) 40542 9 := by
  exact plus h0 (plus h1 (plus (plus h3 h4) h2))

theorem elimination_costBits_2 {x0 x1 x2 x3 x4 x5 : ℕ}
    (h0 : Upper N x0 4 2) (h1 : Upper N x1 4 2) (h2 : Upper N x2 8102 7) (h3 : Upper N x3 0 0)
    (h4 : Upper N x4 32424 9) (h5 : Upper N x5 32432 9) :
    Upper N (Elimination.costBits x0 x1 x2 x3 x4 x5) 72967 9 := by
  exact plus (plus (plus h4 h3) (elimination_sizeBits_2 h0 h1 h3 h5 (plus h2 h3))) (constant N
      1)

theorem elimination_smallBits_2 {x0 x1 x2 x3 : ℕ}
    (h0 : Upper N x0 4 2) (h1 : Upper N x1 4 2) (h2 : Upper N x2 8102 7) (h3 : Upper N x3 0 0) :
    Upper N (Elimination.smallBits x0 x1 x2 x3) 72967 9 := by
  exact elimination_costBits_2 h0 h1 h2 h3 (times (plus h1 (plus h2 h3)) h1)
      (pivot_inverseBits_3 h1 (plus h2 h3))

theorem elimination_sizeBits_3 {x0 x1 x2 x3 x4 : ℕ}
    (h0 : Upper N x0 4 2) (h1 : Upper N x1 4 2) (h2 : Upper N x2 0 0) (h3 : Upper N x3 32432 9)
    (h4 : Upper N x4 8106 7) :
    Upper N (Elimination.sizeBits x0 x1 x2 x3 x4) 40546 9 := by
  exact plus h0 (plus h1 (plus (plus h3 h4) h2))

theorem elimination_liftBits {x0 x1 x2 x3 x4 : ℕ}
    (h0 : Upper N x0 4 2) (h1 : Upper N x1 4 2) (h2 : Upper N x2 8102 7) (h3 : Upper N x3 0 0)
    (h4 : Upper N x4 8106 7) :
    Upper N (Elimination.liftBits x0 x1 x2 x3 x4) 113518 9 := by
  exact plus (plus (plus h0 (elimination_smallBits_2 h0 h1 h2 h3)) (elimination_sizeBits_3 h0 h1
      h3 (pivot_inverseBits_3 h1 (plus h2 h3)) h4)) (constant N 1)

theorem stableOrder_sectionBits {x0 x1 x2 : ℕ}
    (h0 : Upper N x0 4 2) (h1 : Upper N x1 4 2) (h2 : Upper N x2 4045 7) :
    Upper N (StableOrder.sectionBits x0 x1 x2) 113518 9 := by
  exact elimination_liftBits h0 h0 (stableOrder_sensorBits h0 h2) (constant N 0)
      (stableOrder_qBasisBits h0 h1 h2)

theorem stableOrder_coverBits {x0 x1 : ℕ}
    (h0 : Upper N x0 4 2) (h1 : Upper N x1 4045 7) :
    Upper N (StableOrder.coverBits x0 x1) 72967 9 := by
  exact elimination_smallBits_2 h0 h0 (stableOrder_sensorBits h0 h1) (constant N 0)

theorem corner_mulBits {x0 x1 x2 x3 : ℕ}
    (h0 : Upper N x0 4 2) (h1 : Upper N x1 4045 7) (h2 : Upper N x2 113518 9) (h3 : Upper N x3
    113518 9) :
    Upper N (Corner.mulBits x0 x1 x2 x3) 231089 9 := by
  exact plus h0 (plus h3 (plus h0 (plus h2 h1)))

theorem forms_gridBits_2 {x0 x1 : ℕ}
    (h0 : Upper N x0 4 2) (h1 : Upper N x1 8106 7) :
    Upper N (Forms.gridBits x0 x1) 8113 7 := by
  exact plus (plus (plus (plus (constant N 1) h0) h1) (constant N 1)) (constant N 1)

theorem stableOrder_coeffBits_3 {x0 x1 x2 : ℕ}
    (h0 : Upper N x0 4 2) (h1 : Upper N x1 8106 7) (h2 : Upper N x2 239191 9) :
    Upper N (StableOrder.coeffBits x0 x1 x2) 271644 9 := by
  exact plus (plus (constant N 1) (times (forms_gridBits_2 h0 h1) h0)) h2

theorem stableOrder_imageBits {x0 x1 x2 x3 : ℕ}
    (h0 : Upper N x0 4 2) (h1 : Upper N x1 4 2) (h2 : Upper N x2 4045 7) (h3 : Upper N x3 231089
    9) :
    Upper N (StableOrder.imageBits x0 x1 x2 x3) 271644 9 := by
  exact stableOrder_coeffBits_3 h1 (stableOrder_qBasisBits h0 h1 h2) (plus
      (stableOrder_sensorBits h0 h2) h3)

theorem stableOrder_qTableBits {x0 x1 x2 : ℕ}
    (h0 : Upper N x0 4 2) (h1 : Upper N x1 4 2) (h2 : Upper N x2 4045 7) :
    Upper N (StableOrder.qTableBits x0 x1 x2) 271644 9 := by
  exact stableOrder_imageBits h0 h1 h2 (corner_mulBits h0 h2 (stableOrder_sectionBits h0 h1 h2)
      (stableOrder_sectionBits h0 h1 h2))

theorem stableOrder_coeffBits_4 {x0 x1 x2 : ℕ}
    (h0 : Upper N x0 4 2) (h1 : Upper N x1 8106 7) (h2 : Upper N x2 11117 7) :
    Upper N (StableOrder.coeffBits x0 x1 x2) 43570 9 := by
  exact plus (plus (constant N 1) (times (forms_gridBits_2 h0 h1) h0)) h2

theorem stableOrder_imageBits_2 {x0 x1 x2 x3 : ℕ}
    (h0 : Upper N x0 4 2) (h1 : Upper N x1 4 2) (h2 : Upper N x2 4045 7) (h3 : Upper N x3 3015
    7) :
    Upper N (StableOrder.imageBits x0 x1 x2 x3) 43570 9 := by
  exact stableOrder_coeffBits_4 h1 (stableOrder_qBasisBits h0 h1 h2) (plus
      (stableOrder_sensorBits h0 h2) h3)

theorem comparisons_length {x0 : ℕ}
    (h0 : Upper N x0 1 1) :
    Upper N (Comparisons.length x0) 3 2 := by
  exact plus (plus (times h0 h0) (times h0 h0)) (constant N 1)

theorem sG_cutoffAt {x0 : ℕ}
    (h0 : Upper N x0 3 2) :
    Upper N (WilliamsSSE.SG.cutoffAt x0) 288 4 := by
  exact times (times (constant N 32) h0) h0

theorem comparisons_degree {x0 : ℕ}
    (h0 : Upper N x0 1 1) :
    Upper N (Comparisons.degree x0) 288 4 := by
  exact sG_cutoffAt (comparisons_length h0)

theorem comparisons_stateBits {x0 : ℕ}
    (h0 : Upper N x0 1 1) :
    Upper N (Comparisons.stateBits x0) 83234 9 := by
  exact plus h0 (plus (times h0 h0) (times (times (plus (plus (comparisons_degree h0) (constant
      N 0)) (constant N 1)) (comparisons_degree h0)) h0))

end WilliamsSSE.Paper.ShortLag.Majorant
