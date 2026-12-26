import Paper.CostInput

/-! # Polynomial bounds for the final lag exponent -/
set_option autoImplicit false
namespace WilliamsSSE.Paper

theorem ShortLag.periodBits_polynomial {n : ℕ → ℕ}
    (h_n : Costed n) :
    Costed (fun z => ShortLag.periodBits (n z)) := by
  exact (Costed.add (Costed.mul (Costed.add h_n (Costed.const 1)) (Costed.add h_n (Costed.const 1)))
      (Costed.add h_n (Costed.const 1)))

theorem ShortLag.trimBits_polynomial {n b : ℕ → ℕ}
    (h_n : Costed n) (h_b : Costed b) :
    Costed (fun z => ShortLag.trimBits (n z) (b z)) := by
  exact (StableOrder.powerBits_polynomial h_n h_b (Costed.add (Costed.const 1) h_n))

theorem ShortLag.liveBits_polynomial {n b : ℕ → ℕ}
    (h_n : Costed n) (h_b : Costed b) :
    Costed (fun z => ShortLag.liveBits (n z) (b z)) := by
  exact (StableOrder.rawBits_polynomial (Costed.add h_n h_n) h_n h_n (Costed.mul (Costed.add h_n h_n)
      (Costed.add h_n h_n)) (Costed.mul (Costed.add h_n h_n) (Costed.add h_n h_n)) (Costed.mul
      (Costed.add h_n h_n) (Costed.add h_n h_n)) h_b (ShortLag.periodBits_polynomial h_n))

theorem ShortLag.bits_polynomial {n b : ℕ → ℕ}
    (h_n : Costed n) (h_b : Costed b) :
    Costed (fun z => ShortLag.bits (n z) (b z)) := by
  exact (Costed.add (Costed.add h_n (Costed.add (Costed.add (ShortLag.liveBits_polynomial h_n
      (ShortLag.trimBits_polynomial h_n h_b)) h_n) (Costed.const 1))) (Costed.const 1))

theorem ShortLag.polynomial_cost {n : ℕ → ℕ}
    (h_n : Costed n) :
    Costed (fun z => ShortLag.polynomial (n z)) := by
  exact (ShortLag.bits_polynomial h_n h_n)

end WilliamsSSE.Paper
