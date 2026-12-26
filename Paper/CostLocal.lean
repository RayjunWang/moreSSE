import Paper.PolynomialCost

/-! # Polynomial bounds for lattices and comparisons -/
set_option autoImplicit false
namespace WilliamsSSE.Paper

theorem Forms.workBits_polynomial {s a : ℕ → ℕ}
    (h_s : Costed s) (h_a : Costed a) :
    Costed (fun z => Forms.workBits (s z) (a z)) := by
  exact (Costed.add (Costed.add (Costed.const 0) (Costed.add h_s h_a)) (Costed.const 1))

theorem Forms.gridBits_polynomial {s a : ℕ → ℕ}
    (h_s : Costed s) (h_a : Costed a) :
    Costed (fun z => Forms.gridBits (s z) (a z)) := by
  exact (Costed.add (Costed.add (Costed.add (Costed.add (Costed.const 1) h_s) h_a) (Costed.const 1))
      (Costed.const 1))

theorem Forms.traceBits_polynomial {s a : ℕ → ℕ}
    (h_s : Costed s) (h_a : Costed a) :
    Costed (fun z => Forms.traceBits (s z) (a z)) := by
  exact (Costed.add h_s (Costed.add h_s (Costed.add h_a h_a)))

theorem Forms.sizeBits_polynomial {n r t : ℕ → ℕ}
    (h_n : Costed n) (h_r : Costed r) (h_t : Costed t) :
    Costed (fun z => Forms.sizeBits (n z) (r z) (t z)) := by
  exact (Costed.add (Costed.add h_r (Costed.add (Costed.add h_n (Costed.const 1)) (Costed.add
      (Costed.mul (Costed.mul (Costed.add (Costed.const 3) h_r) (Costed.const 2)) h_n) h_t)))
      (Costed.const 1))

theorem Pivot.inverseBits_polynomial {m t : ℕ → ℕ}
    (h_m : Costed m) (h_t : Costed t) :
    Costed (fun z => Pivot.inverseBits (m z) (t z)) := by
  exact (Costed.add h_m (Costed.add h_m (Costed.mul (Costed.add h_m h_t) h_m)))

theorem Frames.correctedBits_polynomial {r a k : ℕ → ℕ}
    (h_r : Costed r) (h_a : Costed a) (h_k : Costed k) :
    Costed (fun z => Frames.correctedBits (r z) (a z) (k z)) := by
  exact (Costed.add h_r (Costed.add (Costed.add h_r (Costed.add (Costed.mul (Costed.add h_r h_a) h_k)
      h_a)) (Costed.mul (Costed.add h_r h_a) h_k)))

theorem Forms.digitBits_polynomial {a : ℕ → ℕ}
    (h_a : Costed a) :
    Costed (fun z => Forms.digitBits (a z)) := by
  exact (Costed.add (Costed.add (Costed.add (Costed.const 1) h_a) (Costed.const 0)) (Costed.const 1))

theorem Comparisons.length_polynomial {u : ℕ → ℕ}
    (h_u : Costed u) :
    Costed (fun z => Comparisons.length (u z)) := by
  exact (Costed.add (Costed.add (Costed.mul h_u h_u) (Costed.mul h_u h_u)) (Costed.const 1))

theorem Forms.capBits_polynomial {n a : ℕ → ℕ}
    (h_n : Costed n) (h_a : Costed a) :
    Costed (fun z => Forms.capBits (n z) (a z)) := by
  exact (Costed.add (Costed.add (Costed.const 1) (Costed.mul (Forms.gridBits_polynomial h_n h_a) h_n))
      (Costed.add h_a h_a))

theorem Forms.dualBits_polynomial {s a : ℕ → ℕ}
    (h_s : Costed s) (h_a : Costed a) :
    Costed (fun z => Forms.dualBits (s z) (a z)) := by
  exact (Costed.add (Costed.const 1) (Costed.mul (Forms.gridBits_polynomial h_s
      (Forms.traceBits_polynomial h_s h_a)) h_s))

theorem Frames.kernelBits_polynomial {m t : ℕ → ℕ}
    (h_m : Costed m) (h_t : Costed t) :
    Costed (fun z => Frames.kernelBits (m z) (t z)) := by
  exact (Costed.add (Costed.add h_m (Costed.add (Pivot.inverseBits_polynomial h_m h_t) h_t))
      (Costed.const 1))

theorem Forms.tupleBits_polynomial {s n a : ℕ → ℕ}
    (h_s : Costed s) (h_n : Costed n) (h_a : Costed a) :
    Costed (fun z => Forms.tupleBits (s z) (n z) (a z)) := by
  exact (Costed.mul (Forms.digitBits_polynomial h_a) (Costed.mul (Costed.mul h_n h_n) (Costed.add h_s
      (Costed.const 1))))

theorem Comparisons.degree_polynomial {u : ℕ → ℕ}
    (h_u : Costed u) :
    Costed (fun z => Comparisons.degree (u z)) := by
  exact (Costed.cutoff (Comparisons.length_polynomial h_u))

theorem Local.transitionBits_polynomial {n r t : ℕ → ℕ}
    (h_n : Costed n) (h_r : Costed r) (h_t : Costed t) :
    Costed (fun z => Local.transitionBits (n z) (r z) (t z)) := by
  exact (Forms.capBits_polynomial h_n (Forms.sizeBits_polynomial h_n h_r h_t))

theorem Forms.limitBits_polynomial {s n a : ℕ → ℕ}
    (h_s : Costed s) (h_n : Costed n) (h_a : Costed a) :
    Costed (fun z => Forms.limitBits (s z) (n z) (a z)) := by
  have h_c := (Forms.workBits_polynomial h_s h_a)
  exact (Costed.add (Costed.add (Costed.add (Costed.add (Costed.add (Costed.add (Costed.const 1) h_n)
      (Costed.const 1)) h_c) (Costed.const 1)) (Costed.add (Costed.add (Costed.add h_s h_s)
      (Forms.dualBits_polynomial h_s h_a)) (Costed.add h_c (Costed.add (Costed.mul (Costed.const 2)
      h_n) h_c)))) (Costed.const 1))

theorem Frames.choiceBits_polynomial {m n r t : ℕ → ℕ}
    (h_m : Costed m) (h_n : Costed n) (h_r : Costed r) (h_t : Costed t) :
    Costed (fun z => Frames.choiceBits (m z) (n z) (r z) (t z)) := by
  exact (Costed.add h_n (Costed.add (Frames.kernelBits_polynomial h_m h_t) h_r))

theorem Comparisons.stateBits_polynomial {u : ℕ → ℕ}
    (h_u : Costed u) :
    Costed (fun z => Comparisons.stateBits (u z)) := by
  exact (Costed.add h_u (Costed.add (Costed.mul h_u h_u) (Costed.mul (Costed.mul (Costed.add
      (Costed.add (Comparisons.degree_polynomial h_u) (Costed.const 0)) (Costed.const 1))
      (Comparisons.degree_polynomial h_u)) h_u)))

theorem Local.roomBits_polynomial {n r a : ℕ → ℕ}
    (h_n : Costed n) (h_r : Costed r) (h_a : Costed a) :
    Costed (fun z => Local.roomBits (n z) (r z) (a z)) := by
  have h_f := (Local.transitionBits_polynomial h_n h_r (Costed.const 1))
  exact (Costed.add (Costed.add (Costed.add (Costed.add (Costed.add (Costed.add (Costed.add (Costed.add
      h_r (Costed.const 1)) (Costed.const 1)) h_a) (Costed.const 1)) h_f) (Costed.const 1)) (Costed.add
      h_n (Costed.add h_a h_f))) (Costed.const 1))

theorem Frames.matrixBits_polynomial {s r t : ℕ → ℕ}
    (h_s : Costed s) (h_r : Costed r) (h_t : Costed t) :
    Costed (fun z => Frames.matrixBits (s z) (r z) (t z)) := by
  exact (Frames.choiceBits_polynomial (Costed.mul h_s (Costed.mul h_r h_r)) (Costed.mul h_r h_r) h_r
      (Costed.add h_t (Costed.const 1)))

theorem Local.envelopeBits_polynomial {n r a b : ℕ → ℕ}
    (h_n : Costed n) (h_r : Costed r) (h_a : Costed a) (h_b : Costed b) :
    Costed (fun z => Local.envelopeBits (n z) (r z) (a z) (b z)) := by
  exact (Costed.add (Costed.add (Costed.add (Costed.add (Costed.add (Costed.add (Costed.const 1) h_b)
      (Costed.const 1)) (Local.transitionBits_polynomial h_n h_r (Costed.const 1))) (Costed.const 1))
      (Forms.capBits_polynomial h_n (Local.roomBits_polynomial h_n h_r h_a))) (Costed.const 1))

theorem Frames.denominatorBits_polynomial {s r t : ℕ → ℕ}
    (h_s : Costed s) (h_r : Costed r) (h_t : Costed t) :
    Costed (fun z => Frames.denominatorBits (s z) (r z) (t z)) := by
  exact (Costed.mul (Costed.add h_r (Frames.matrixBits_polynomial h_s h_r h_t)) h_r)

theorem Local.totalBits_polynomial {s n a b c : ℕ → ℕ}
    (h_s : Costed s) (h_n : Costed n) (h_a : Costed a) (h_b : Costed b) (h_c : Costed c) :
    Costed (fun z => Local.totalBits (s z) (n z) (a z) (b z) (c z)) := by
  have h_r := (Forms.limitBits_polynomial h_s h_n h_c)
  have h_e := (Local.envelopeBits_polynomial h_n h_r h_a h_b)
  exact (Costed.add (Costed.add h_e (Local.transitionBits_polynomial h_n h_r h_e)) (Costed.const 1))

theorem Frames.budget_polynomial {s r t : ℕ → ℕ}
    (h_s : Costed s) (h_r : Costed r) (h_t : Costed t) :
    Costed (fun z => Frames.budget (s z) (r z) (t z)) := by
  exact (Costed.add (Frames.matrixBits_polynomial h_s h_r h_t) (Frames.denominatorBits_polynomial h_s
      h_r h_t))

theorem Frames.localBits_polynomial {s r t : ℕ → ℕ}
    (h_s : Costed s) (h_r : Costed r) (h_t : Costed t) :
    Costed (fun z => Frames.localBits (s z) (r z) (t z)) := by
  exact (Costed.add h_r (Costed.add (Costed.add h_r (Costed.add (Frames.budget_polynomial h_s h_r h_t)
      h_t)) (Frames.budget_polynomial h_s h_r h_t)))

theorem Frames.endBits_polynomial {s r t k : ℕ → ℕ}
    (h_s : Costed s) (h_r : Costed r) (h_t : Costed t) (h_k : Costed k) :
    Costed (fun z => Frames.endBits (s z) (r z) (t z) (k z)) := by
  exact (Costed.add h_r (Costed.add (Frames.budget_polynomial h_s h_r h_t) (Costed.mul (Costed.add h_r
      (Frames.localBits_polynomial h_s h_r h_t)) h_k)))

theorem Frames.cycleBits_polynomial {s r t k : ℕ → ℕ}
    (h_s : Costed s) (h_r : Costed r) (h_t : Costed t) (h_k : Costed k) :
    Costed (fun z => Frames.cycleBits (s z) (r z) (t z) (k z)) := by
  exact (Frames.correctedBits_polynomial h_r (Frames.localBits_polynomial h_s h_r h_t) h_k)

end WilliamsSSE.Paper
