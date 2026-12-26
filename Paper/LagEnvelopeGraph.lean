import Paper.LagEnvelopeQuotient

/-! # Lag exponent bounds for the integral representation graph -/
set_option autoImplicit false
namespace WilliamsSSE.Paper.ShortLag.Majorant
variable {N : ℕ}

theorem forms_workBits {x0 x1 : ℕ}
    (h0 : Upper N x0 4 2) (h1 : Upper N x1 271644 9) :
    Upper N (Forms.workBits x0 x1) 271649 9 := by
  exact plus (plus (constant N 0) (plus h0 h1)) (constant N 1)

theorem corner_roomBits {x0 x1 x2 x3 : ℕ}
    (h0 : Upper N x0 4 2) (h1 : Upper N x1 4 2) (h2 : Upper N x2 271644 9) (h3 : Upper N x3
    43570 9) :
    Upper N (Corner.roomBits x0 x1 x2 x3) 630446 9 := by
  have u0 := forms_workBits h0 h2
  exact plus (plus (plus (plus (plus (plus (constant N 1) h3) (constant N 1)) u0) (constant N
      1)) (plus h1 (plus u0 h3))) (constant N 1)

theorem forms_gridBits_3 {x0 x1 : ℕ}
    (h0 : Upper N x0 4 2) (h1 : Upper N x1 630446 9) :
    Upper N (Forms.gridBits x0 x1) 630453 9 := by
  exact plus (plus (plus (plus (constant N 1) h0) h1) (constant N 1)) (constant N 1)

theorem forms_capBits {x0 x1 : ℕ}
    (h0 : Upper N x0 4 2) (h1 : Upper N x1 630446 9) :
    Upper N (Forms.capBits x0 x1) 3782705 11 := by
  exact plus (plus (constant N 1) (times (forms_gridBits_3 h0 h1) h0)) (plus h1 h1)

theorem forms_traceBits_2 {x0 x1 : ℕ}
    (h0 : Upper N x0 4 2) (h1 : Upper N x1 271644 9) :
    Upper N (Forms.traceBits x0 x1) 543296 9 := by
  exact plus h0 (plus h0 (plus h1 h1))

theorem forms_gridBits_4 {x0 x1 : ℕ}
    (h0 : Upper N x0 4 2) (h1 : Upper N x1 543296 9) :
    Upper N (Forms.gridBits x0 x1) 543303 9 := by
  exact plus (plus (plus (plus (constant N 1) h0) h1) (constant N 1)) (constant N 1)

theorem forms_dualBits {x0 x1 : ℕ}
    (h0 : Upper N x0 4 2) (h1 : Upper N x1 271644 9) :
    Upper N (Forms.dualBits x0 x1) 2173213 11 := by
  exact plus (constant N 1) (times (forms_gridBits_4 h0 (forms_traceBits_2 h0 h1)) h0)

theorem forms_limitBits {x0 x1 x2 : ℕ}
    (h0 : Upper N x0 4 2) (h1 : Upper N x1 4 2) (h2 : Upper N x2 271644 9) :
    Upper N (Forms.limitBits x0 x1 x2) 2988184 11 := by
  have u0 := forms_workBits h0 h2
  exact plus (plus (plus (plus (plus (plus (constant N 1) h1) (constant N 1)) u0) (constant N
      1)) (plus (plus (plus h0 h0) (forms_dualBits h0 h2)) (plus u0 (plus (times (constant N 2)
      h1) u0)))) (constant N 1)

theorem forms_sizeBits {x0 x1 x2 : ℕ}
    (h0 : Upper N x0 4 2) (h1 : Upper N x1 2988184 11) (h2 : Upper N x2 1 0) :
    Upper N (Forms.sizeBits x0 x1 x2) 26893687 13 := by
  exact plus (plus h1 (plus (plus h0 (constant N 1)) (plus (times (times (plus (constant N 3)
      h1) (constant N 2)) h0) h2))) (constant N 1)

theorem forms_gridBits_5 {x0 x1 : ℕ}
    (h0 : Upper N x0 4 2) (h1 : Upper N x1 26893687 13) :
    Upper N (Forms.gridBits x0 x1) 26893694 13 := by
  exact plus (plus (plus (plus (constant N 1) h0) h1) (constant N 1)) (constant N 1)

theorem forms_capBits_2 {x0 x1 : ℕ}
    (h0 : Upper N x0 4 2) (h1 : Upper N x1 26893687 13) :
    Upper N (Forms.capBits x0 x1) 161362151 15 := by
  exact plus (plus (constant N 1) (times (forms_gridBits_5 h0 h1) h0)) (plus h1 h1)

theorem local_transitionBits {x0 x1 x2 : ℕ}
    (h0 : Upper N x0 4 2) (h1 : Upper N x1 2988184 11) (h2 : Upper N x2 1 0) :
    Upper N (Local.transitionBits x0 x1 x2) 161362151 15 := by
  exact forms_capBits_2 h0 (forms_sizeBits h0 h1 h2)

theorem local_roomBits {x0 x1 x2 : ℕ}
    (h0 : Upper N x0 4 2) (h1 : Upper N x1 2988184 11) (h2 : Upper N x2 202 5) :
    Upper N (Local.roomBits x0 x1 x2) 325712899 15 := by
  have u0 := local_transitionBits h0 h1 (constant N 1)
  exact plus (plus (plus (plus (plus (plus (plus (plus h1 (constant N 1)) (constant N 1)) h2)
      (constant N 1)) u0) (constant N 1)) (plus h0 (plus h2 u0))) (constant N 1)

theorem forms_gridBits_6 {x0 x1 : ℕ}
    (h0 : Upper N x0 4 2) (h1 : Upper N x1 325712899 15) :
    Upper N (Forms.gridBits x0 x1) 325712906 15 := by
  exact plus (plus (plus (plus (constant N 1) h0) h1) (constant N 1)) (constant N 1)

theorem forms_capBits_3 {x0 x1 : ℕ}
    (h0 : Upper N x0 4 2) (h1 : Upper N x1 325712899 15) :
    Upper N (Forms.capBits x0 x1) 1954277423 17 := by
  exact plus (plus (constant N 1) (times (forms_gridBits_6 h0 h1) h0)) (plus h1 h1)

theorem local_envelopeBits {x0 x1 x2 x3 : ℕ}
    (h0 : Upper N x0 4 2) (h1 : Upper N x1 2988184 11) (h2 : Upper N x2 202 5) (h3 : Upper N x3
    3782705 11) :
    Upper N (Local.envelopeBits x0 x1 x2 x3) 2119422283 17 := by
  exact plus (plus (plus (plus (plus (plus (constant N 1) h3) (constant N 1))
      (local_transitionBits h0 h1 (constant N 1))) (constant N 1)) (forms_capBits_3 h0
      (local_roomBits h0 h1 h2))) (constant N 1)

theorem forms_sizeBits_2 {x0 x1 x2 : ℕ}
    (h0 : Upper N x0 4 2) (h1 : Upper N x1 2988184 11) (h2 : Upper N x2 2119422283 17) :
    Upper N (Forms.sizeBits x0 x1 x2) 2146315969 17 := by
  exact plus (plus h1 (plus (plus h0 (constant N 1)) (plus (times (times (plus (constant N 3)
      h1) (constant N 2)) h0) h2))) (constant N 1)

theorem forms_gridBits_7 {x0 x1 : ℕ}
    (h0 : Upper N x0 4 2) (h1 : Upper N x1 2146315969 17) :
    Upper N (Forms.gridBits x0 x1) 2146315976 17 := by
  exact plus (plus (plus (plus (constant N 1) h0) h1) (constant N 1)) (constant N 1)

theorem forms_capBits_4 {x0 x1 : ℕ}
    (h0 : Upper N x0 4 2) (h1 : Upper N x1 2146315969 17) :
    Upper N (Forms.capBits x0 x1) 12877895843 19 := by
  exact plus (plus (constant N 1) (times (forms_gridBits_7 h0 h1) h0)) (plus h1 h1)

theorem local_transitionBits_2 {x0 x1 x2 : ℕ}
    (h0 : Upper N x0 4 2) (h1 : Upper N x1 2988184 11) (h2 : Upper N x2 2119422283 17) :
    Upper N (Local.transitionBits x0 x1 x2) 12877895843 19 := by
  exact forms_capBits_4 h0 (forms_sizeBits_2 h0 h1 h2)

theorem local_totalBits {x0 x1 x2 x3 x4 : ℕ}
    (h0 : Upper N x0 4 2) (h1 : Upper N x1 4 2) (h2 : Upper N x2 202 5) (h3 : Upper N x3 3782705
    11) (h4 : Upper N x4 271644 9) :
    Upper N (Local.totalBits x0 x1 x2 x3 x4) 14997318127 19 := by
  have u0 := forms_limitBits h0 h1 h4
  have u1 := local_envelopeBits h1 u0 h2 h3
  exact plus (plus u1 (local_transitionBits_2 h1 u0 u1)) (constant N 1)

theorem corner_graphBits {x0 x1 x2 x3 x4 : ℕ}
    (h0 : Upper N x0 4 2) (h1 : Upper N x1 4 2) (h2 : Upper N x2 271644 9) (h3 : Upper N x3
    43570 9) (h4 : Upper N x4 202 5) :
    Upper N (Corner.graphBits x0 x1 x2 x3 x4) 14997318127 19 := by
  exact local_totalBits h0 h1 h4 (forms_capBits h1 (corner_roomBits h0 h1 h2 h3)) h2

theorem corner_allowance {x0 x1 x2 x3 x4 : ℕ}
    (h0 : Upper N x0 4 2) (h1 : Upper N x1 4 2) (h2 : Upper N x2 271644 9) (h3 : Upper N x3
    43570 9) (h4 : Upper N x4 202 5) :
    Upper N (Corner.allowance x0 x1 x2 x3 x4) 14997318329 19 := by
  exact plus (corner_graphBits h0 h1 h2 h3 h4) h4

end WilliamsSSE.Paper.ShortLag.Majorant
