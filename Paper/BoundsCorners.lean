import Paper.BoundsOrbit

/-! # Monotonicity of the size estimates for localized corners -/
set_option autoImplicit false
namespace WilliamsSSE.Paper

@[gcongr] theorem Corner.seBits_bound_mono
    {q q' : ℕ} {c c' : ℕ} {k k' : ℕ} {j j' : ℕ}
    (q_le : q ≤ q') (c_le : c ≤ c') (k_le : k ≤ k') (j_le : j ≤ j') :
    Corner.seBits q c k j ≤
      Corner.seBits q' c' k' j' := by
  unfold Corner.seBits
  dsimp only
  gcongr

@[gcongr] theorem Corner.mulBits_bound_mono
    {s s' : ℕ} {r r' : ℕ} {H H' : ℕ} {B B' : ℕ}
    (s_le : s ≤ s') (r_le : r ≤ r') (H_le : H ≤ H') (B_le : B ≤ B') :
    Corner.mulBits s r H B ≤
      Corner.mulBits s' r' H' B' := by
  unfold Corner.mulBits
  gcongr

@[gcongr] theorem Corner.roomBits_bound_mono
    {s s' : ℕ} {n n' : ℕ} {u u' : ℕ} {v v' : ℕ}
    (s_le : s ≤ s') (n_le : n ≤ n') (u_le : u ≤ u') (v_le : v ≤ v') :
    Corner.roomBits s n u v ≤
      Corner.roomBits s' n' u' v' := by
  unfold Corner.roomBits
  dsimp only
  gcongr

@[gcongr] theorem Corner.layerBits_bound_mono
    {s s' : ℕ} {α α' : ℕ} {β β' : ℕ} {a a' : ℕ}
    (s_le : s ≤ s') (α_le : α ≤ α') (β_le : β ≤ β') (a_le : a ≤ a') :
    Corner.layerBits s α β a ≤
      Corner.layerBits s' α' β' a' := by
  unfold Corner.layerBits
  gcongr

@[gcongr] theorem Corner.projectBits_bound_mono
    {s s' : ℕ} {s₀ s₀' : ℕ} {α α' : ℕ} {β β' : ℕ} {δ δ' : ℕ} {ℓ ℓ' : ℕ}
    (s_le : s ≤ s') (s₀_le : s₀ ≤ s₀') (α_le : α ≤ α') (β_le : β ≤ β') (δ_le : δ ≤ δ') (ℓ_le : ℓ ≤ ℓ') :
    Corner.projectBits s s₀ α β δ ℓ ≤
      Corner.projectBits s' s₀' α' β' δ' ℓ' := by
  unfold Corner.projectBits
  gcongr

@[gcongr] theorem Corner.capBits_bound_mono
    {s s' : ℕ} {h h' : ℕ} {u u' : ℕ} {v v' : ℕ} {t t' : ℕ}
    (s_le : s ≤ s') (h_le : h ≤ h') (u_le : u ≤ u') (v_le : v ≤ v') (t_le : t ≤ t') :
    Corner.capBits s h u v t ≤
      Corner.capBits s' h' u' v' t' := by
  unfold Corner.capBits
  dsimp only
  gcongr

@[gcongr] theorem Corner.price_bound_mono
    {n n' : ℕ} {u u' : ℕ} {v v' : ℕ} {ℓ ℓ' : ℕ}
    (n_le : n ≤ n') (u_le : u ≤ u') (v_le : v ≤ v') (ℓ_le : ℓ ≤ ℓ') :
    Corner.price n u v ℓ ≤
      Corner.price n' u' v' ℓ' := by
  unfold Corner.price
  gcongr

@[gcongr] theorem Corner.seriesBits_bound_mono
    {s s' : ℕ} {α α' : ℕ} {β β' : ℕ} {a a' : ℕ} {j j' : ℕ}
    (s_le : s ≤ s') (α_le : α ≤ α') (β_le : β ≤ β') (a_le : a ≤ a') (j_le : j ≤ j') :
    Corner.seriesBits s α β a j ≤
      Corner.seriesBits s' α' β' a' j' := by
  unfold Corner.seriesBits
  gcongr

@[gcongr] theorem Corner.precisionBits_bound_mono
    {s s' : ℕ} {h h' : ℕ} {u u' : ℕ} {v v' : ℕ} {t t' : ℕ} {b b' : ℕ}
    (s_le : s ≤ s') (h_le : h ≤ h') (u_le : u ≤ u') (v_le : v ≤ v') (t_le : t ≤ t') (b_le : b ≤ b') :
    Corner.precisionBits s h u v t b ≤
      Corner.precisionBits s' h' u' v' t' b' := by
  unfold Corner.precisionBits
  dsimp only
  gcongr

@[gcongr] theorem Corner.pathBits_bound_mono
    {s s' : ℕ} {n n' : ℕ} {ℓ ℓ' : ℕ} {u u' : ℕ}
    (s_le : s ≤ s') (n_le : n ≤ n') (ℓ_le : ℓ ≤ ℓ') (u_le : u ≤ u') :
    Corner.pathBits s n ℓ u ≤
      Corner.pathBits s' n' ℓ' u' := by
  unfold Corner.pathBits
  gcongr

@[gcongr] theorem Corner.timeBits_bound_mono
    {s s' : ℕ} {n n' : ℕ} {ℓ ℓ' : ℕ}
    (s_le : s ≤ s') (n_le : n ≤ n') (ℓ_le : ℓ ≤ ℓ') :
    Corner.timeBits s n ℓ ≤
      Corner.timeBits s' n' ℓ' := by
  unfold Corner.timeBits
  gcongr

@[gcongr] theorem Corner.liftBits_bound_mono
    {s s' : ℕ} {s₀ s₀' : ℕ} {α α' : ℕ} {β β' : ℕ} {δ δ' : ℕ} {ℓ ℓ' : ℕ} {h h' : ℕ}
    (s_le : s ≤ s') (s₀_le : s₀ ≤ s₀') (α_le : α ≤ α') (β_le : β ≤ β') (δ_le : δ ≤ δ') (ℓ_le : ℓ ≤ ℓ') (h_le : h ≤ h') :
    Corner.liftBits s s₀ α β δ ℓ h ≤
      Corner.liftBits s' s₀' α' β' δ' ℓ' h' := by
  unfold Corner.liftBits
  gcongr

@[gcongr] theorem Corner.costBits_bound_mono
    {s s' : ℕ} {n n' : ℕ} {ℓ ℓ' : ℕ} {u u' : ℕ} {h h' : ℕ}
    (s_le : s ≤ s') (n_le : n ≤ n') (ℓ_le : ℓ ≤ ℓ') (u_le : u ≤ u') (h_le : h ≤ h') :
    Corner.costBits s n ℓ u h ≤
      Corner.costBits s' n' ℓ' u' h' := by
  unfold Corner.costBits
  gcongr

@[gcongr] theorem Corner.graphBits_bound_mono
    {s s' : ℕ} {n n' : ℕ} {u u' : ℕ} {v v' : ℕ} {a₀ a₀' : ℕ}
    (s_le : s ≤ s') (n_le : n ≤ n') (u_le : u ≤ u') (v_le : v ≤ v') (a₀_le : a₀ ≤ a₀') :
    Corner.graphBits s n u v a₀ ≤
      Corner.graphBits s' n' u' v' a₀' := by
  unfold Corner.graphBits
  gcongr

@[gcongr] theorem Corner.allowance_bound_mono
    {s s' : ℕ} {n n' : ℕ} {u u' : ℕ} {v v' : ℕ} {a a' : ℕ}
    (s_le : s ≤ s') (n_le : n ≤ n') (u_le : u ≤ u') (v_le : v ≤ v') (a_le : a ≤ a') :
    Corner.allowance s n u v a ≤
      Corner.allowance s' n' u' v' a' := by
  unfold Corner.allowance
  gcongr

@[gcongr] theorem Corner.frameBits_bound_mono
    {s s' : ℕ} {n n' : ℕ} {ℓ ℓ' : ℕ} {k k' : ℕ} {r r' : ℕ}
    (s_le : s ≤ s') (n_le : n ≤ n') (ℓ_le : ℓ ≤ ℓ') (k_le : k ≤ k') (r_le : r ≤ r') :
    Corner.frameBits s n ℓ k r ≤
      Corner.frameBits s' n' ℓ' k' r' := by
  unfold Corner.frameBits
  dsimp only
  gcongr

@[gcongr] theorem Corner.elapsedBits_bound_mono
    {d d' : ℕ} {s s' : ℕ} {α α' : ℕ} {γ γ' : ℕ} {K K' : ℕ} {j j' : ℕ} {β β' : ℕ} {δ δ' : ℕ}
    (d_le : d ≤ d') (s_le : s ≤ s') (α_le : α ≤ α') (γ_le : γ ≤ γ') (K_le : K ≤ K') (j_le : j ≤ j') (β_le : β ≤ β') (δ_le : δ ≤ δ') :
    Corner.elapsedBits d s α γ K j β δ ≤
      Corner.elapsedBits d' s' α' γ' K' j' β' δ' := by
  unfold Corner.elapsedBits
  gcongr

@[gcongr] theorem Corner.durationBits_bound_mono
    {D D' : ℕ} {s s' : ℕ} {s₀ s₀' : ℕ} {n₀ n₀' : ℕ} {α α' : ℕ} {β β' : ℕ} {γ γ' : ℕ} {δ δ' : ℕ} {η η' : ℕ} {θ θ' : ℕ} {ρ ρ' : ℕ} {α₀ α₀' : ℕ} {β₀ β₀' : ℕ} {κ κ' : ℕ} {ν ν' : ℕ} {h h' : ℕ}
    (D_le : D ≤ D') (s_le : s ≤ s') (s₀_le : s₀ ≤ s₀') (n₀_le : n₀ ≤ n₀') (α_le : α ≤ α') (β_le : β ≤ β') (γ_le : γ ≤ γ') (δ_le : δ ≤ δ') (η_le : η ≤ η') (θ_le : θ ≤ θ') (ρ_le : ρ ≤ ρ') (α₀_le : α₀ ≤ α₀') (β₀_le : β₀ ≤ β₀') (κ_le : κ ≤ κ') (ν_le : ν ≤ ν') (h_le : h ≤ h') :
    Corner.durationBits D s s₀ n₀ α β γ δ η θ ρ α₀ β₀ κ ν h ≤
      Corner.durationBits D' s' s₀' n₀' α' β' γ' δ' η' θ' ρ' α₀' β₀' κ' ν' h' := by
  unfold Corner.durationBits
  dsimp only
  gcongr

@[gcongr] theorem Corner.lagBits_bound_mono
    {D D' : ℕ} {s s' : ℕ} {s₀ s₀' : ℕ} {n₀ n₀' : ℕ} {α α' : ℕ} {β β' : ℕ} {γ γ' : ℕ} {δ δ' : ℕ} {η η' : ℕ} {θ θ' : ℕ} {ρ ρ' : ℕ} {α₀ α₀' : ℕ} {β₀ β₀' : ℕ} {κ κ' : ℕ} {ν ν' : ℕ} {h h' : ℕ} {t₁ t₁' : ℕ} {t₂ t₂' : ℕ}
    (D_le : D ≤ D') (s_le : s ≤ s') (s₀_le : s₀ ≤ s₀') (n₀_le : n₀ ≤ n₀') (α_le : α ≤ α') (β_le : β ≤ β') (γ_le : γ ≤ γ') (δ_le : δ ≤ δ') (η_le : η ≤ η') (θ_le : θ ≤ θ') (ρ_le : ρ ≤ ρ') (α₀_le : α₀ ≤ α₀') (β₀_le : β₀ ≤ β₀') (κ_le : κ ≤ κ') (ν_le : ν ≤ ν') (h_le : h ≤ h') (t₁_le : t₁ ≤ t₁') (t₂_le : t₂ ≤ t₂') :
    Corner.lagBits D s s₀ n₀ α β γ δ η θ ρ α₀ β₀ κ ν h t₁ t₂ ≤
      Corner.lagBits D' s' s₀' n₀' α' β' γ' δ' η' θ' ρ' α₀' β₀' κ' ν' h' t₁' t₂' := by
  unfold Corner.lagBits
  dsimp only
  gcongr

end WilliamsSSE.Paper
