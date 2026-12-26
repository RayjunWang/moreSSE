import Paper.CostOrbit

/-! # Polynomial bounds for localized corners -/
set_option autoImplicit false
namespace WilliamsSSE.Paper

theorem Corner.seBits_polynomial {q c k j : ℕ → ℕ}
    (h_q : Costed q) (h_c : Costed c) (h_k : Costed k) (h_j : Costed j) :
    Costed (fun z => Corner.seBits (q z) (c z) (k z) (j z)) := by
  have h_n := (Costed.add (Costed.add (Costed.add (Costed.add (Costed.add (Costed.add h_c h_k)
      (Costed.const 1)) h_j) (Costed.const 1)) (Costed.const 0)) (Costed.const 1))
  exact (Costed.add h_q (Costed.add (Costed.add h_n h_n) (Costed.const 1)))

theorem Corner.mulBits_polynomial {s r H B : ℕ → ℕ}
    (h_s : Costed s) (h_r : Costed r) (h_H : Costed H) (h_B : Costed B) :
    Costed (fun z => Corner.mulBits (s z) (r z) (H z) (B z)) := by
  exact (Costed.add h_s (Costed.add h_B (Costed.add h_s (Costed.add h_H h_r))))

theorem Corner.roomBits_polynomial {s n u v : ℕ → ℕ}
    (h_s : Costed s) (h_n : Costed n) (h_u : Costed u) (h_v : Costed v) :
    Costed (fun z => Corner.roomBits (s z) (n z) (u z) (v z)) := by
  have h_t := (Forms.workBits_polynomial h_s h_u)
  exact (Costed.add (Costed.add (Costed.add (Costed.add (Costed.add (Costed.add (Costed.const 1) h_v)
      (Costed.const 1)) h_t) (Costed.const 1)) (Costed.add h_n (Costed.add h_t h_v))) (Costed.const 1))

theorem Corner.layerBits_polynomial {s α β a : ℕ → ℕ}
    (h_s : Costed s) (h_α : Costed α) (h_β : Costed β) (h_a : Costed a) :
    Costed (fun z => Corner.layerBits (s z) (α z) (β z) (a z)) := by
  exact (Costed.add (Costed.add h_a (Corner.mulBits_polynomial h_s h_α (Costed.add (Costed.add
      (Corner.mulBits_polynomial h_s h_α h_a h_a) h_β) (Costed.const 1)) (Costed.const 0)))
      (Costed.const 1))

theorem Corner.projectBits_polynomial {s s₀ α β δ ℓ : ℕ → ℕ}
    (h_s : Costed s) (h_s₀ : Costed s₀) (h_α : Costed α) (h_β : Costed β) (h_δ : Costed δ) (h_ℓ :
      Costed ℓ) :
    Costed (fun z => Corner.projectBits (s z) (s₀ z) (α z) (β z) (δ z) (ℓ z)) := by
  exact (Corner.mulBits_polynomial h_s h_α (Corner.mulBits_polynomial h_s h_α h_β (Costed.add h_s₀
      (Costed.add h_ℓ h_δ))) h_β)

theorem Corner.capBits_polynomial {s h u v t : ℕ → ℕ}
    (h_s : Costed s) (h_h : Costed h) (h_u : Costed u) (h_v : Costed v) (h_t : Costed t) :
    Costed (fun z => Corner.capBits (s z) (h z) (u z) (v z) (t z)) := by
  have h_c := (Costed.add h_t (Costed.mul (Costed.add (Costed.add (Costed.const 0) (Costed.add
      (Costed.add (Costed.add h_s h_s) h_t) h_u)) (Costed.const 1)) h_h))
  exact (Costed.add h_s (Corner.mulBits_polynomial h_s h_u (Corner.mulBits_polynomial h_s h_u h_v h_c)
      h_v))

theorem Corner.price_polynomial {n u v ℓ : ℕ → ℕ}
    (h_n : Costed n) (h_u : Costed u) (h_v : Costed v) (h_ℓ : Costed ℓ) :
    Costed (fun z => Corner.price (n z) (u z) (v z) (ℓ z)) := by
  exact (Costed.add h_n (Costed.add (Costed.add h_n (Costed.add (Forms.capBits_polynomial h_n h_u)
      h_ℓ)) h_v))

theorem Corner.seriesBits_polynomial {s α β a j : ℕ → ℕ}
    (h_s : Costed s) (h_α : Costed α) (h_β : Costed β) (h_a : Costed a) (h_j : Costed j) :
    Costed (fun z => Corner.seriesBits (s z) (α z) (β z) (a z) (j z)) := by
  exact (Costed.add h_a (Costed.mul h_j (Corner.layerBits_polynomial h_s h_α h_β h_a)))

theorem Corner.precisionBits_polynomial {s h u v t b : ℕ → ℕ}
    (h_s : Costed s) (h_h : Costed h) (h_u : Costed u) (h_v : Costed v) (h_t : Costed t) (h_b : Costed
      b) :
    Costed (fun z => Corner.precisionBits (s z) (h z) (u z) (v z) (t z) (b z)) := by
  have h_p := (Costed.add h_h (Costed.add h_s (Costed.add h_b (Corner.capBits_polynomial h_s h_h h_u
      h_v h_t))))
  exact (Costed.add h_p (Costed.mul (Costed.add (Costed.add (Costed.const 0) (Costed.add (Costed.add
      (Costed.add h_s h_s) h_p) h_u)) (Costed.const 1)) h_h))

theorem Corner.pathBits_polynomial {s n ℓ u : ℕ → ℕ}
    (h_s : Costed s) (h_n : Costed n) (h_ℓ : Costed ℓ) (h_u : Costed u) :
    Costed (fun z => Corner.pathBits (s z) (n z) (ℓ z) (u z)) := by
  exact (Costed.add (Costed.add (Forms.tupleBits_polynomial h_s h_n h_ℓ) (Costed.add h_u (Costed.add
      (Costed.add (Costed.add (Costed.const 1) (Forms.tupleBits_polynomial h_s h_n h_ℓ)) (Costed.const
      0)) (Costed.const 1)))) (Costed.const 1))

theorem Corner.timeBits_polynomial {s n ℓ : ℕ → ℕ}
    (h_s : Costed s) (h_n : Costed n) (h_ℓ : Costed ℓ) :
    Costed (fun z => Corner.timeBits (s z) (n z) (ℓ z)) := by
  exact (Costed.add h_s (Costed.add (Costed.add h_n h_ℓ) (Costed.add (Costed.add (Costed.add
      (Costed.const 1) (Forms.tupleBits_polynomial h_s h_n h_ℓ)) (Costed.const 0)) (Costed.const 1))))

theorem Corner.liftBits_polynomial {s s₀ α β δ ℓ h : ℕ → ℕ}
    (h_s : Costed s) (h_s₀ : Costed s₀) (h_α : Costed α) (h_β : Costed β) (h_δ : Costed δ) (h_ℓ :
      Costed ℓ) (h_h : Costed h) :
    Costed (fun z => Corner.liftBits (s z) (s₀ z) (α z) (β z) (δ z) (ℓ z) (h z)) := by
  exact (Corner.seriesBits_polynomial h_s h_α h_β (Corner.projectBits_polynomial h_s h_s₀ h_α h_β h_δ
      h_ℓ) (Costed.sub h_h 1))

theorem Corner.costBits_polynomial {s n ℓ u h : ℕ → ℕ}
    (h_s : Costed s) (h_n : Costed n) (h_ℓ : Costed ℓ) (h_u : Costed u) (h_h : Costed h) :
    Costed (fun z => Corner.costBits (s z) (n z) (ℓ z) (u z) (h z)) := by
  exact (Costed.add (Costed.add (Costed.add h_u (Costed.const 0)) (Costed.const 1)) (Costed.add
      (Costed.add (Costed.const 1) h_h) (Corner.timeBits_polynomial h_s h_n h_ℓ)))

theorem Corner.graphBits_polynomial {s n u v a₀ : ℕ → ℕ}
    (h_s : Costed s) (h_n : Costed n) (h_u : Costed u) (h_v : Costed v) (h_a₀ : Costed a₀) :
    Costed (fun z => Corner.graphBits (s z) (n z) (u z) (v z) (a₀ z)) := by
  exact (Local.totalBits_polynomial h_s h_n h_a₀ (Forms.capBits_polynomial h_n
      (Corner.roomBits_polynomial h_s h_n h_u h_v)) h_u)

theorem Corner.allowance_polynomial {s n u v a : ℕ → ℕ}
    (h_s : Costed s) (h_n : Costed n) (h_u : Costed u) (h_v : Costed v) (h_a : Costed a) :
    Costed (fun z => Corner.allowance (s z) (n z) (u z) (v z) (a z)) := by
  exact (Costed.add (Corner.graphBits_polynomial h_s h_n h_u h_v h_a) h_a)

theorem Corner.frameBits_polynomial {s n ℓ k r : ℕ → ℕ}
    (h_s : Costed s) (h_n : Costed n) (h_ℓ : Costed ℓ) (h_k : Costed k) (h_r : Costed r) :
    Costed (fun z => Corner.frameBits (s z) (n z) (ℓ z) (k z) (r z)) := by
  have h_d := (Frames.endBits_polynomial (Costed.add h_s (Costed.const 1)) h_n h_ℓ h_k)
  have h_h := (Frames.cycleBits_polynomial (Costed.add h_s (Costed.const 1)) h_n h_ℓ h_k)
  exact (Costed.add (Costed.add (Costed.add h_d (Corner.price_polynomial h_n h_r h_r h_d)) h_h)
      (Corner.price_polynomial h_n h_r h_r h_h))

theorem Corner.elapsedBits_polynomial {d s α γ K j β δ : ℕ → ℕ}
    (h_d : Costed d) (h_s : Costed s) (h_α : Costed α) (h_γ : Costed γ) (h_K : Costed K) (h_j : Costed
      j) (h_β : Costed β) (h_δ : Costed δ) :
    Costed (fun z => Corner.elapsedBits (d z) (s z) (α z) (γ z) (K z) (j z) (β z) (δ z)) := by
  exact (Costed.add (Costed.add (Orbit.polynomial_polynomial h_d h_α (Costed.add h_s (Costed.add
      (Costed.add (Costed.add h_β h_δ) (Costed.const 1)) h_γ))) (Costed.add (Costed.add (Costed.add h_j
      (Costed.const 0)) (Costed.const 1)) (Orbit.polynomial_polynomial h_d h_α (Costed.add h_s
      (Costed.add h_K h_γ))))) (Costed.const 1))

theorem Corner.durationBits_polynomial {D s s₀ n₀ α β γ δ η θ ρ α₀ β₀ κ ν h : ℕ → ℕ}
    (h_D : Costed D) (h_s : Costed s) (h_s₀ : Costed s₀) (h_n₀ : Costed n₀) (h_α : Costed α) (h_β :
      Costed β) (h_γ : Costed γ) (h_δ : Costed δ) (h_η : Costed η) (h_θ : Costed θ) (h_ρ : Costed ρ)
      (h_α₀ : Costed α₀) (h_β₀ : Costed β₀) (h_κ : Costed κ) (h_ν : Costed ν) (h_h : Costed h) :
    Costed (fun z => Corner.durationBits (D z) (s z) (s₀ z) (n₀ z) (α z) (β z) (γ z) (δ z) (η z) (θ z)
      (ρ z) (α₀ z) (β₀ z) (κ z) (ν z) (h z)) := by
  have h_ℓ := (Corner.allowance_polynomial h_s₀ h_n₀ h_α₀ h_β₀ h_γ)
  have h_R := (Corner.roomBits_polynomial h_s₀ h_n₀ h_α₀ h_β₀)
  have h_C := (Corner.liftBits_polynomial h_s h_s₀ h_α h_β h_δ (Corner.frameBits_polynomial h_s₀ h_n₀
      h_ℓ h_κ h_R) h_h)
  exact (Corner.elapsedBits_polynomial h_D h_s h_η h_θ h_C (Corner.pathBits_polynomial h_s₀ h_n₀ h_ℓ
      h_ν) h_β (Corner.precisionBits_polynomial h_s h_h h_α h_β h_ρ h_ν))

theorem Corner.lagBits_polynomial {D s s₀ n₀ α β γ δ η θ ρ α₀ β₀ κ ν h t₁ t₂ : ℕ → ℕ}
    (h_D : Costed D) (h_s : Costed s) (h_s₀ : Costed s₀) (h_n₀ : Costed n₀) (h_α : Costed α) (h_β :
      Costed β) (h_γ : Costed γ) (h_δ : Costed δ) (h_η : Costed η) (h_θ : Costed θ) (h_ρ : Costed ρ)
      (h_α₀ : Costed α₀) (h_β₀ : Costed β₀) (h_κ : Costed κ) (h_ν : Costed ν) (h_h : Costed h) (h_t₁ :
      Costed t₁) (h_t₂ : Costed t₂) :
    Costed (fun z => Corner.lagBits (D z) (s z) (s₀ z) (n₀ z) (α z) (β z) (γ z) (δ z) (η z) (θ z) (ρ z)
      (α₀ z) (β₀ z) (κ z) (ν z) (h z) (t₁ z) (t₂ z)) := by
  have h_ℓ := (Corner.allowance_polynomial h_s₀ h_n₀ h_α₀ h_β₀ h_γ)
  have h_u := (Corner.durationBits_polynomial h_D h_s h_s₀ h_n₀ h_α h_β h_γ h_δ h_η h_θ h_ρ h_α₀ h_β₀
      h_κ h_ν h_h)
  exact (Corner.seBits_polynomial h_t₁ h_t₂ (Corner.costBits_polynomial h_s₀ h_n₀ h_ℓ h_ν h_h) h_u)

end WilliamsSSE.Paper
