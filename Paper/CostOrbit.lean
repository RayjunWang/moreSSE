import Paper.CostLocal

/-! # Polynomial bounds for orbit delays -/
set_option autoImplicit false
namespace WilliamsSSE.Paper

theorem Orbit.powered_polynomial {d a t : ℕ → ℕ}
    (h_d : Costed d) (h_a : Costed a) (h_t : Costed t) :
    Costed (fun z => Orbit.powered (d z) (a z) (t z)) := by
  exact (Costed.mul (Costed.add h_d h_a) h_t)

theorem Orbit.exponentBits_polynomial {d a b c s : ℕ → ℕ}
    (h_d : Costed d) (h_a : Costed a) (h_b : Costed b) (h_c : Costed c) (h_s : Costed s) :
    Costed (fun z => Orbit.exponentBits (d z) (a z) (b z) (c z) (s z)) := by
  exact (Costed.add (Costed.add (Costed.add (Costed.add (Costed.const 1) h_c) (Costed.const 1))
      (Costed.add (Costed.add h_d (Costed.add (Costed.add (Costed.add (Costed.add h_d h_a) h_s) h_b)
      (Costed.const 1))) (Costed.const 1))) (Costed.const 1))

theorem Orbit.feeBits_polynomial {u d : ℕ → ℕ}
    (h_u : Costed u) (h_d : Costed d) :
    Costed (fun z => Orbit.feeBits (u z) (d z)) := by
  exact (Costed.mul (Costed.add (Costed.add (Costed.mul h_u (Costed.const 2)) (Costed.add (Costed.const
      2) h_u)) (Costed.const 1)) h_d)

theorem Orbit.inverseBits_polynomial {u d : ℕ → ℕ}
    (h_u : Costed u) (h_d : Costed d) :
    Costed (fun z => Orbit.inverseBits (u z) (d z)) := by
  exact (Costed.add h_u (Costed.add (Costed.add (Costed.add h_d (Costed.const 0)) (Costed.const 1))
      (Costed.add h_u (Costed.mul h_u h_d))))

theorem Orbit.dataBits_polynomial {e d a b c : ℕ → ℕ}
    (h_e : Costed e) (h_d : Costed d) (h_a : Costed a) (h_b : Costed b) (h_c : Costed c) :
    Costed (fun z => Orbit.dataBits (e z) (d z) (a z) (b z) (c z)) := by
  have h_t := (Costed.add (Costed.mul (Costed.add (Costed.add (Costed.const 0) (Costed.add h_d
      (Costed.add h_e h_a))) (Costed.const 1)) (Costed.mul (Costed.const 2) h_d)) h_b)
  have h_v := (Costed.mul (Costed.add (Costed.add (Costed.const 0) (Costed.add h_e h_a)) (Costed.const
      1)) (Costed.mul (Costed.const 2) h_d))
  exact (Costed.add (Costed.add (Costed.add (Costed.add (Costed.const 0) (Costed.add (Costed.add h_e
      h_v) h_c)) (Costed.const 1)) (Costed.add (Costed.add h_e h_v) (Costed.add h_d (Costed.add
      (Costed.add h_e h_c) h_t)))) (Costed.const 1))

theorem Orbit.detBits_polynomial {e d a : ℕ → ℕ}
    (h_e : Costed e) (h_d : Costed d) (h_a : Costed a) :
    Costed (fun z => Orbit.detBits (e z) (d z) (a z)) := by
  exact (Costed.add (Costed.mul h_d h_d) (Costed.mul (Costed.add h_e h_a) h_d))

theorem Orbit.radBits_polynomial {d a : ℕ → ℕ}
    (h_d : Costed d) (h_a : Costed a) :
    Costed (fun z => Orbit.radBits (d z) (a z)) := by
  exact (Costed.add (Costed.add (Costed.const 0) (Costed.add h_d h_a)) (Costed.const 1))

theorem Orbit.width_polynomial {d a : ℕ → ℕ}
    (h_d : Costed d) (h_a : Costed a) :
    Costed (fun z => Orbit.width (d z) (a z)) := by
  exact (Orbit.powered_polynomial h_d h_a h_d)

theorem Orbit.rangeCost_polynomial {d a b t : ℕ → ℕ}
    (h_d : Costed d) (h_a : Costed a) (h_b : Costed b) (h_t : Costed t) :
    Costed (fun z => Orbit.rangeCost (d z) (a z) (b z) (t z)) := by
  exact (Costed.add h_d (Costed.add (Orbit.powered_polynomial h_d h_a h_t) h_b))

theorem Orbit.intervalBits_polynomial {u d : ℕ → ℕ}
    (h_u : Costed u) (h_d : Costed d) :
    Costed (fun z => Orbit.intervalBits (u z) (d z)) := by
  exact (Costed.add (Costed.add (Costed.const 0) (Costed.add (Costed.add (Costed.add (Costed.add
      (Costed.const 1) (Orbit.feeBits_polynomial h_u h_d)) (Costed.mul (Costed.const 1) h_d)) h_d)
      (Costed.mul (Costed.const 1) h_d))) (Costed.const 1))

theorem Orbit.recoveryBits_polynomial {u d : ℕ → ℕ}
    (h_u : Costed u) (h_d : Costed d) :
    Costed (fun z => Orbit.recoveryBits (u z) (d z)) := by
  exact (Costed.add (Costed.add (Costed.const 2) h_u) (Costed.add (Orbit.feeBits_polynomial h_u h_d)
      h_u))

theorem Orbit.blockBits_polynomial {u d : ℕ → ℕ}
    (h_u : Costed u) (h_d : Costed d) :
    Costed (fun z => Orbit.blockBits (u z) (d z)) := by
  exact (Costed.add (Orbit.inverseBits_polynomial h_u h_d) (Costed.add (Costed.const 1) (Costed.add
      (Costed.add (Costed.add (Costed.add h_u (Costed.add (Orbit.feeBits_polynomial h_u h_d) h_u))
      (Costed.const 1)) (Costed.const 0)) (Costed.const 1))))

theorem Orbit.rangeBits_polynomial {d a : ℕ → ℕ}
    (h_d : Costed d) (h_a : Costed a) :
    Costed (fun z => Orbit.rangeBits (d z) (a z)) := by
  exact (Costed.add (Costed.mul (Orbit.radBits_polynomial h_d h_a) h_d) (Orbit.radBits_polynomial h_d
      h_a))

theorem Orbit.specBits_polynomial {e d a : ℕ → ℕ}
    (h_e : Costed e) (h_d : Costed d) (h_a : Costed a) :
    Costed (fun z => Orbit.specBits (e z) (d z) (a z)) := by
  have h_u := (Costed.mul (Costed.mul h_e h_e) (Costed.mul h_d h_d))
  exact (Costed.add (Costed.add (Costed.const 2) (Costed.mul (Orbit.radBits_polynomial h_u (Costed.add
      (Costed.add (Costed.add h_a h_a) (Costed.add h_a h_a)) (Costed.const 1))) h_u)) (Costed.mul
      (Orbit.radBits_polynomial h_e h_a) (Costed.const 2)))

theorem Orbit.inputWidth_polynomial {d a b : ℕ → ℕ}
    (h_d : Costed d) (h_a : Costed a) (h_b : Costed b) :
    Costed (fun z => Orbit.inputWidth (d z) (a z) (b z)) := by
  exact (Orbit.rangeCost_polynomial h_d h_a h_b h_d)

theorem Orbit.waitingBits_polynomial {u d : ℕ → ℕ}
    (h_u : Costed u) (h_d : Costed d) :
    Costed (fun z => Orbit.waitingBits (u z) (d z)) := by
  exact (Costed.add (Costed.add (Costed.add (Costed.add (Costed.add (Costed.add (Costed.add (Costed.add
      (Costed.const 0) (Costed.add h_d (Costed.add (Costed.add (Costed.const 0)
      (Orbit.intervalBits_polynomial h_u h_d)) (Costed.const 1)))) (Costed.const 1)) h_d) (Costed.const
      1)) (Costed.add (Orbit.blockBits_polynomial h_u h_d) h_d)) (Costed.const 1))
      (Orbit.recoveryBits_polynomial h_u h_d)) (Costed.const 1))

theorem Orbit.recordBits_polynomial {e d a : ℕ → ℕ}
    (h_e : Costed e) (h_d : Costed d) (h_a : Costed a) :
    Costed (fun z => Orbit.recordBits (e z) (d z) (a z)) := by
  exact (Costed.add (Costed.add (Costed.add (Costed.add (Costed.add (Costed.add (Costed.const 1)
      (Orbit.rangeBits_polynomial h_e h_a)) (Costed.const 1)) (Orbit.rangeBits_polynomial h_e
      (Costed.add (Costed.add h_a h_a) (Costed.const 1)))) (Costed.const 1))
      (Orbit.rangeBits_polynomial h_e (Orbit.detBits_polynomial h_e (Costed.add h_d (Costed.const 1))
      (Costed.add (Costed.add h_a h_a) (Costed.const 1))))) (Costed.const 1))

theorem Orbit.timeBits_polynomial {d B q h a b c : ℕ → ℕ}
    (h_d : Costed d) (h_B : Costed B) (h_q : Costed q) (h_h : Costed h) (h_a : Costed a) (h_b : Costed
      b) (h_c : Costed c) :
    Costed (fun z => Orbit.timeBits (d z) (B z) (q z) (h z) (a z) (b z) (c z)) := by
  have h_s := (Orbit.waitingBits_polynomial h_h h_d)
  exact (Costed.add (Costed.add (Costed.add (Costed.add h_d h_s) (Costed.const 1)) (Costed.add h_q
      (Costed.add (Costed.add h_d (Costed.mul h_B (Costed.const 2))) (Costed.add (Costed.add
      (Costed.add (Costed.add (Costed.add (Costed.const 1) (Orbit.exponentBits_polynomial h_d h_a h_b
      h_c h_s)) (Costed.const 2)) (Costed.const 1)) (Costed.add h_d h_B)) (Costed.const 1)))))
      (Costed.const 1))

theorem Orbit.scalarBits_polynomial {e d a b : ℕ → ℕ}
    (h_e : Costed e) (h_d : Costed d) (h_a : Costed a) (h_b : Costed b) :
    Costed (fun z => Orbit.scalarBits (e z) (d z) (a z) (b z)) := by
  exact (Costed.add (Costed.add (Costed.add (Costed.add (Orbit.recordBits_polynomial h_e h_d h_b)
      (Orbit.specBits_polynomial h_e h_d h_a)) (Costed.const 1)) (Orbit.radBits_polynomial h_d h_a))
      (Costed.const 1))

theorem Orbit.phaseBits_polynomial {d e a b : ℕ → ℕ}
    (h_d : Costed d) (h_e : Costed e) (h_a : Costed a) (h_b : Costed b) :
    Costed (fun z => Orbit.phaseBits (d z) (e z) (a z) (b z)) := by
  exact (Orbit.scalarBits_polynomial h_e h_d h_a (Orbit.dataBits_polynomial h_e h_d h_a h_b (Costed.add
      h_e (Orbit.detBits_polynomial h_e h_e (Costed.add (Costed.add (Costed.add (Costed.add h_a h_a)
      (Costed.const 1)) (Costed.const 0)) (Costed.const 1))))))

theorem Orbit.parameter_polynomial {d a b : ℕ → ℕ}
    (h_d : Costed d) (h_a : Costed a) (h_b : Costed b) :
    Costed (fun z => Orbit.parameter (d z) (a z) (b z)) := by
  exact (Orbit.phaseBits_polynomial h_d h_d (Orbit.width_polynomial h_d h_a)
      (Orbit.inputWidth_polynomial h_d h_a h_b))

theorem Orbit.stageBits_polynomial {d a b : ℕ → ℕ}
    (h_d : Costed d) (h_a : Costed a) (h_b : Costed b) :
    Costed (fun z => Orbit.stageBits (d z) (a z) (b z)) := by
  exact (Orbit.timeBits_polynomial h_d (Orbit.powered_polynomial h_d (Orbit.width_polynomial h_d h_a)
      (Costed.mul (Costed.const 2) h_d)) (Costed.mul (Costed.const 2) h_d) (Orbit.parameter_polynomial
      h_d h_a h_b) (Orbit.width_polynomial h_d h_a) (Orbit.inputWidth_polynomial h_d h_a h_b)
      (Orbit.parameter_polynomial h_d h_a h_b))

theorem Orbit.polynomial_polynomial {d a b : ℕ → ℕ}
    (h_d : Costed d) (h_a : Costed a) (h_b : Costed b) :
    Costed (fun z => Orbit.polynomial (d z) (a z) (b z)) := by
  exact (Costed.mul (Costed.add (Costed.const 1) (Costed.add (Costed.add (Costed.const 0) (Costed.add
      h_d (Orbit.stageBits_polynomial h_d h_a h_b))) (Costed.const 1))) h_d)

end WilliamsSSE.Paper
