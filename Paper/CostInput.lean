import Paper.CostCorners

/-! # Polynomial bounds for the filtered input algebras -/
set_option autoImplicit false
namespace WilliamsSSE.Paper

theorem Elimination.sizeBits_polynomial {n r h t w : ℕ → ℕ}
    (h_n : Costed n) (h_r : Costed r) (h_h : Costed h) (h_t : Costed t) (h_w : Costed w) :
    Costed (fun z => Elimination.sizeBits (n z) (r z) (h z) (t z) (w z)) := by
  exact (Costed.add h_n (Costed.add h_r (Costed.add (Costed.add h_t h_w) h_h)))

theorem StableOrder.mulBits_polynomial {s a b : ℕ → ℕ}
    (h_s : Costed s) (h_a : Costed a) (h_b : Costed b) :
    Costed (fun z => StableOrder.mulBits (s z) (a z) (b z)) := by
  exact (Costed.add h_s (Costed.add h_a h_b))

theorem StableOrder.powerBits_polynomial {s a k : ℕ → ℕ}
    (h_s : Costed s) (h_a : Costed a) (h_k : Costed k) :
    Costed (fun z => StableOrder.powerBits (s z) (a z) (k z)) := by
  exact (Costed.mul (Costed.add (Costed.add (Costed.add h_s h_a) (Costed.const 0)) (Costed.const 1))
      h_k)

theorem StableOrder.testsBits_polynomial {s u : ℕ → ℕ}
    (h_s : Costed s) (h_u : Costed u) :
    Costed (fun z => StableOrder.testsBits (s z) (u z)) := by
  exact (Costed.add (Costed.add (Costed.add (Costed.add (Costed.add h_s h_u) (Costed.add h_s h_u))
      (Costed.const 1)) (Costed.const 0)) (Costed.const 1))

theorem StableOrder.coeffBits_polynomial {s r u : ℕ → ℕ}
    (h_s : Costed s) (h_r : Costed r) (h_u : Costed u) :
    Costed (fun z => StableOrder.coeffBits (s z) (r z) (u z)) := by
  exact (Costed.add (Costed.add (Costed.const 1) (Costed.mul (Forms.gridBits_polynomial h_s h_r) h_s))
      h_u)

theorem StableOrder.sensorBits_polynomial {s h : ℕ → ℕ}
    (h_s : Costed s) (h_h : Costed h) :
    Costed (fun z => StableOrder.sensorBits (s z) (h z)) := by
  exact (Costed.add h_s (Forms.traceBits_polynomial h_s h_h))

theorem Elimination.costBits_polynomial {n r m h d t : ℕ → ℕ}
    (h_n : Costed n) (h_r : Costed r) (h_m : Costed m) (h_h : Costed h) (h_d : Costed d) (h_t : Costed
      t) :
    Costed (fun z => Elimination.costBits (n z) (r z) (m z) (h z) (d z) (t z)) := by
  exact (Costed.add (Costed.add (Costed.add h_d h_h) (Elimination.sizeBits_polynomial h_n h_r h_h h_t
      (Costed.add h_m h_h))) (Costed.const 1))

theorem StableOrder.minorBits_polynomial {s a : ℕ → ℕ}
    (h_s : Costed s) (h_a : Costed a) :
    Costed (fun z => StableOrder.minorBits (s z) (a z)) := by
  have h_n := (Costed.add (Costed.mul h_s h_s) (Costed.const 1))
  exact (Costed.mul (Costed.add h_s (StableOrder.powerBits_polynomial h_s h_a (Costed.add (Costed.add
      h_n h_n) (Costed.const 1)))) h_s)

theorem StableOrder.inverseBits_polynomial {s a : ℕ → ℕ}
    (h_s : Costed s) (h_a : Costed a) :
    Costed (fun z => StableOrder.inverseBits (s z) (a z)) := by
  have h_n := (Costed.add (Costed.mul h_s h_s) (Costed.const 1))
  have h_w := (Pivot.inverseBits_polynomial h_s (StableOrder.powerBits_polynomial h_s h_a (Costed.add
      (Costed.add h_n h_n) (Costed.const 1))))
  exact (StableOrder.mulBits_polynomial h_s (StableOrder.mulBits_polynomial h_s
      (StableOrder.powerBits_polynomial h_s h_a h_n) h_w) (StableOrder.powerBits_polynomial h_s h_a
      h_n))

theorem StableOrder.qBasisBits_polynomial {s n h : ℕ → ℕ}
    (h_s : Costed s) (h_n : Costed n) (h_h : Costed h) :
    Costed (fun z => StableOrder.qBasisBits (s z) (n z) (h z)) := by
  exact (Costed.add h_n (StableOrder.sensorBits_polynomial h_s h_h))

theorem Elimination.smallBits_polynomial {n r m h : ℕ → ℕ}
    (h_n : Costed n) (h_r : Costed r) (h_m : Costed m) (h_h : Costed h) :
    Costed (fun z => Elimination.smallBits (n z) (r z) (m z) (h z)) := by
  exact (Elimination.costBits_polynomial h_n h_r h_m h_h (Costed.mul (Costed.add h_r (Costed.add h_m
      h_h)) h_r) (Pivot.inverseBits_polynomial h_r (Costed.add h_m h_h)))

theorem StableOrder.projectionBits_polynomial {s a : ℕ → ℕ}
    (h_s : Costed s) (h_a : Costed a) :
    Costed (fun z => StableOrder.projectionBits (s z) (a z)) := by
  exact (StableOrder.mulBits_polynomial h_s h_a (StableOrder.inverseBits_polynomial h_s h_a))

theorem StableOrder.imageBits_polynomial {s n h b : ℕ → ℕ}
    (h_s : Costed s) (h_n : Costed n) (h_h : Costed h) (h_b : Costed b) :
    Costed (fun z => StableOrder.imageBits (s z) (n z) (h z) (b z)) := by
  exact (StableOrder.coeffBits_polynomial h_n (StableOrder.qBasisBits_polynomial h_s h_n h_h)
      (Costed.add (StableOrder.sensorBits_polynomial h_s h_h) h_b))

theorem Elimination.liftBits_polynomial {n r m h w : ℕ → ℕ}
    (h_n : Costed n) (h_r : Costed r) (h_m : Costed m) (h_h : Costed h) (h_w : Costed w) :
    Costed (fun z => Elimination.liftBits (n z) (r z) (m z) (h z) (w z)) := by
  exact (Costed.add (Costed.add (Costed.add h_n (Elimination.smallBits_polynomial h_n h_r h_m h_h))
      (Elimination.sizeBits_polynomial h_n h_r h_h (Pivot.inverseBits_polynomial h_r (Costed.add h_m
      h_h)) h_w)) (Costed.const 1))

theorem StableOrder.coverBits_polynomial {s h : ℕ → ℕ}
    (h_s : Costed s) (h_h : Costed h) :
    Costed (fun z => StableOrder.coverBits (s z) (h z)) := by
  exact (Elimination.smallBits_polynomial h_s h_s (StableOrder.sensorBits_polynomial h_s h_h)
      (Costed.const 0))

theorem StableOrder.orderBits_polynomial {s u : ℕ → ℕ}
    (h_s : Costed s) (h_u : Costed u) :
    Costed (fun z => StableOrder.orderBits (s z) (u z)) := by
  exact (Elimination.smallBits_polynomial (Costed.mul h_s h_s) (Costed.add (Costed.mul h_s h_s)
      (Costed.mul h_s h_s)) (StableOrder.testsBits_polynomial h_s h_u) (Costed.const 0))

theorem StableOrder.sectionBits_polynomial {s n h : ℕ → ℕ}
    (h_s : Costed s) (h_n : Costed n) (h_h : Costed h) :
    Costed (fun z => StableOrder.sectionBits (s z) (n z) (h z)) := by
  exact (Elimination.liftBits_polynomial h_s h_s (StableOrder.sensorBits_polynomial h_s h_h)
      (Costed.const 0) (StableOrder.qBasisBits_polynomial h_s h_n h_h))

theorem StableOrder.basisBits_polynomial {s m u : ℕ → ℕ}
    (h_s : Costed s) (h_m : Costed m) (h_u : Costed u) :
    Costed (fun z => StableOrder.basisBits (s z) (m z) (u z)) := by
  exact (Costed.add h_m (Costed.add (StableOrder.minorBits_polynomial h_s h_u)
      (StableOrder.orderBits_polynomial h_s h_u)))

theorem StableOrder.qTableBits_polynomial {s n h : ℕ → ℕ}
    (h_s : Costed s) (h_n : Costed n) (h_h : Costed h) :
    Costed (fun z => StableOrder.qTableBits (s z) (n z) (h z)) := by
  exact (StableOrder.imageBits_polynomial h_s h_n h_h (Corner.mulBits_polynomial h_s h_h
      (StableOrder.sectionBits_polynomial h_s h_n h_h) (StableOrder.sectionBits_polynomial h_s h_n
      h_h)))

theorem StableOrder.tableBits_polynomial {s m u : ℕ → ℕ}
    (h_s : Costed s) (h_m : Costed m) (h_u : Costed u) :
    Costed (fun z => StableOrder.tableBits (s z) (m z) (u z)) := by
  exact (StableOrder.coeffBits_polynomial h_m (StableOrder.basisBits_polynomial h_s h_m h_u)
      (StableOrder.mulBits_polynomial h_s (StableOrder.basisBits_polynomial h_s h_m h_u)
      (StableOrder.basisBits_polynomial h_s h_m h_u)))

theorem StableOrder.idBits_polynomial {s m u : ℕ → ℕ}
    (h_s : Costed s) (h_m : Costed m) (h_u : Costed u) :
    Costed (fun z => StableOrder.idBits (s z) (m z) (u z)) := by
  exact (StableOrder.coeffBits_polynomial h_m (StableOrder.basisBits_polynomial h_s h_m h_u)
      (StableOrder.mulBits_polynomial h_s (StableOrder.projectionBits_polynomial h_s h_u) (Costed.const
      0)))

theorem StableOrder.readBits_polynomial {s m u : ℕ → ℕ}
    (h_s : Costed s) (h_m : Costed m) (h_u : Costed u) :
    Costed (fun z => StableOrder.readBits (s z) (m z) (u z)) := by
  exact (StableOrder.mulBits_polynomial h_s (StableOrder.projectionBits_polynomial h_s h_u)
      (StableOrder.basisBits_polynomial h_s h_m h_u))

theorem StableOrder.logicalBits_polynomial {D j m s s₀ n₀ α β γ η θ t₁ t₂ : ℕ → ℕ}
    (h_D : Costed D) (h_j : Costed j) (h_m : Costed m) (h_s : Costed s) (h_s₀ : Costed s₀) (h_n₀ :
      Costed n₀) (h_α : Costed α) (h_β : Costed β) (h_γ : Costed γ) (h_η : Costed η) (h_θ : Costed θ)
      (h_t₁ : Costed t₁) (h_t₂ : Costed t₂) :
    Costed (fun z => StableOrder.logicalBits (D z) (j z) (m z) (s z) (s₀ z) (n₀ z) (α z) (β z) (γ z) (η
      z) (θ z) (t₁ z) (t₂ z)) := by
  exact (Corner.lagBits_polynomial h_D h_s h_s₀ h_n₀ h_α h_β h_γ (StableOrder.sectionBits_polynomial
      h_s h_s₀ h_α) h_η h_θ (StableOrder.coverBits_polynomial h_s h_α)
      (StableOrder.qTableBits_polynomial h_s h_s₀ h_α) (StableOrder.imageBits_polynomial h_s h_s₀ h_α
      h_β) h_m (Costed.add h_m (Comparisons.stateBits_polynomial h_j)) (Costed.add h_s (Costed.const
      1)) h_t₁ h_t₂)

theorem StableOrder.rawBits_polynomial {d j m s s₀ n₀ η t₁ : ℕ → ℕ}
    (h_d : Costed d) (h_j : Costed j) (h_m : Costed m) (h_s : Costed s) (h_s₀ : Costed s₀) (h_n₀ :
      Costed n₀) (h_η : Costed η) (h_t₁ : Costed t₁) :
    Costed (fun z => StableOrder.rawBits (d z) (j z) (m z) (s z) (s₀ z) (n₀ z) (η z) (t₁ z)) := by
  exact (StableOrder.logicalBits_polynomial h_d h_j h_m h_s h_s₀ h_n₀ (StableOrder.tableBits_polynomial
      h_d h_s h_η) (StableOrder.idBits_polynomial h_d h_s h_η) (StableOrder.minorBits_polynomial h_d
      h_η) h_η (StableOrder.readBits_polynomial h_d h_s h_η) h_t₁ (Costed.add (Costed.mul h_d h_d)
      (Costed.const 1)))

end WilliamsSSE.Paper
