import Paper.BoundsCorners

/-! # Monotonicity of the size estimates for the filtered input algebras -/
set_option autoImplicit false
namespace WilliamsSSE.Paper

@[gcongr] theorem Elimination.sizeBits_bound_mono
    {n n' : ℕ} {r r' : ℕ} {h h' : ℕ} {t t' : ℕ} {w w' : ℕ}
    (n_le : n ≤ n') (r_le : r ≤ r') (h_le : h ≤ h') (t_le : t ≤ t') (w_le : w ≤ w') :
    Elimination.sizeBits n r h t w ≤
      Elimination.sizeBits n' r' h' t' w' := by
  unfold Elimination.sizeBits
  gcongr

@[gcongr] theorem StableOrder.mulBits_bound_mono
    {s s' : ℕ} {a a' : ℕ} {b b' : ℕ}
    (s_le : s ≤ s') (a_le : a ≤ a') (b_le : b ≤ b') :
    StableOrder.mulBits s a b ≤
      StableOrder.mulBits s' a' b' := by
  unfold StableOrder.mulBits
  gcongr

@[gcongr] theorem StableOrder.powerBits_bound_mono
    {s s' : ℕ} {a a' : ℕ} {k k' : ℕ}
    (s_le : s ≤ s') (a_le : a ≤ a') (k_le : k ≤ k') :
    StableOrder.powerBits s a k ≤
      StableOrder.powerBits s' a' k' := by
  unfold StableOrder.powerBits
  gcongr

@[gcongr] theorem StableOrder.testsBits_bound_mono
    {s s' : ℕ} {u u' : ℕ}
    (s_le : s ≤ s') (u_le : u ≤ u') :
    StableOrder.testsBits s u ≤
      StableOrder.testsBits s' u' := by
  unfold StableOrder.testsBits
  gcongr

@[gcongr] theorem StableOrder.coeffBits_bound_mono
    {s s' : ℕ} {r r' : ℕ} {u u' : ℕ}
    (s_le : s ≤ s') (r_le : r ≤ r') (u_le : u ≤ u') :
    StableOrder.coeffBits s r u ≤
      StableOrder.coeffBits s' r' u' := by
  unfold StableOrder.coeffBits
  gcongr

@[gcongr] theorem StableOrder.sensorBits_bound_mono
    {s s' : ℕ} {h h' : ℕ}
    (s_le : s ≤ s') (h_le : h ≤ h') :
    StableOrder.sensorBits s h ≤
      StableOrder.sensorBits s' h' := by
  unfold StableOrder.sensorBits
  gcongr

@[gcongr] theorem Elimination.costBits_bound_mono
    {n n' : ℕ} {r r' : ℕ} {m m' : ℕ} {h h' : ℕ} {d d' : ℕ} {t t' : ℕ}
    (n_le : n ≤ n') (r_le : r ≤ r') (m_le : m ≤ m') (h_le : h ≤ h') (d_le : d ≤ d') (t_le : t ≤ t') :
    Elimination.costBits n r m h d t ≤
      Elimination.costBits n' r' m' h' d' t' := by
  unfold Elimination.costBits
  gcongr

@[gcongr] theorem StableOrder.minorBits_bound_mono
    {s s' : ℕ} {a a' : ℕ}
    (s_le : s ≤ s') (a_le : a ≤ a') :
    StableOrder.minorBits s a ≤
      StableOrder.minorBits s' a' := by
  unfold StableOrder.minorBits
  dsimp only
  gcongr

@[gcongr] theorem StableOrder.inverseBits_bound_mono
    {s s' : ℕ} {a a' : ℕ}
    (s_le : s ≤ s') (a_le : a ≤ a') :
    StableOrder.inverseBits s a ≤
      StableOrder.inverseBits s' a' := by
  unfold StableOrder.inverseBits
  dsimp only
  gcongr

@[gcongr] theorem StableOrder.qBasisBits_bound_mono
    {s s' : ℕ} {n n' : ℕ} {h h' : ℕ}
    (s_le : s ≤ s') (n_le : n ≤ n') (h_le : h ≤ h') :
    StableOrder.qBasisBits s n h ≤
      StableOrder.qBasisBits s' n' h' := by
  unfold StableOrder.qBasisBits
  gcongr

@[gcongr] theorem Elimination.smallBits_bound_mono
    {n n' : ℕ} {r r' : ℕ} {m m' : ℕ} {h h' : ℕ}
    (n_le : n ≤ n') (r_le : r ≤ r') (m_le : m ≤ m') (h_le : h ≤ h') :
    Elimination.smallBits n r m h ≤
      Elimination.smallBits n' r' m' h' := by
  unfold Elimination.smallBits
  gcongr

@[gcongr] theorem StableOrder.projectionBits_bound_mono
    {s s' : ℕ} {a a' : ℕ}
    (s_le : s ≤ s') (a_le : a ≤ a') :
    StableOrder.projectionBits s a ≤
      StableOrder.projectionBits s' a' := by
  unfold StableOrder.projectionBits
  gcongr

@[gcongr] theorem StableOrder.imageBits_bound_mono
    {s s' : ℕ} {n n' : ℕ} {h h' : ℕ} {b b' : ℕ}
    (s_le : s ≤ s') (n_le : n ≤ n') (h_le : h ≤ h') (b_le : b ≤ b') :
    StableOrder.imageBits s n h b ≤
      StableOrder.imageBits s' n' h' b' := by
  unfold StableOrder.imageBits
  gcongr

@[gcongr] theorem Elimination.liftBits_bound_mono
    {n n' : ℕ} {r r' : ℕ} {m m' : ℕ} {h h' : ℕ} {w w' : ℕ}
    (n_le : n ≤ n') (r_le : r ≤ r') (m_le : m ≤ m') (h_le : h ≤ h') (w_le : w ≤ w') :
    Elimination.liftBits n r m h w ≤
      Elimination.liftBits n' r' m' h' w' := by
  unfold Elimination.liftBits
  gcongr

@[gcongr] theorem StableOrder.coverBits_bound_mono
    {s s' : ℕ} {h h' : ℕ}
    (s_le : s ≤ s') (h_le : h ≤ h') :
    StableOrder.coverBits s h ≤
      StableOrder.coverBits s' h' := by
  unfold StableOrder.coverBits
  gcongr

@[gcongr] theorem StableOrder.orderBits_bound_mono
    {s s' : ℕ} {u u' : ℕ}
    (s_le : s ≤ s') (u_le : u ≤ u') :
    StableOrder.orderBits s u ≤
      StableOrder.orderBits s' u' := by
  unfold StableOrder.orderBits
  gcongr

@[gcongr] theorem StableOrder.sectionBits_bound_mono
    {s s' : ℕ} {n n' : ℕ} {h h' : ℕ}
    (s_le : s ≤ s') (n_le : n ≤ n') (h_le : h ≤ h') :
    StableOrder.sectionBits s n h ≤
      StableOrder.sectionBits s' n' h' := by
  unfold StableOrder.sectionBits
  gcongr

@[gcongr] theorem StableOrder.basisBits_bound_mono
    {s s' : ℕ} {m m' : ℕ} {u u' : ℕ}
    (s_le : s ≤ s') (m_le : m ≤ m') (u_le : u ≤ u') :
    StableOrder.basisBits s m u ≤
      StableOrder.basisBits s' m' u' := by
  unfold StableOrder.basisBits
  gcongr

@[gcongr] theorem StableOrder.qTableBits_bound_mono
    {s s' : ℕ} {n n' : ℕ} {h h' : ℕ}
    (s_le : s ≤ s') (n_le : n ≤ n') (h_le : h ≤ h') :
    StableOrder.qTableBits s n h ≤
      StableOrder.qTableBits s' n' h' := by
  unfold StableOrder.qTableBits
  gcongr

@[gcongr] theorem StableOrder.tableBits_bound_mono
    {s s' : ℕ} {m m' : ℕ} {u u' : ℕ}
    (s_le : s ≤ s') (m_le : m ≤ m') (u_le : u ≤ u') :
    StableOrder.tableBits s m u ≤
      StableOrder.tableBits s' m' u' := by
  unfold StableOrder.tableBits
  gcongr

@[gcongr] theorem StableOrder.idBits_bound_mono
    {s s' : ℕ} {m m' : ℕ} {u u' : ℕ}
    (s_le : s ≤ s') (m_le : m ≤ m') (u_le : u ≤ u') :
    StableOrder.idBits s m u ≤
      StableOrder.idBits s' m' u' := by
  unfold StableOrder.idBits
  gcongr

@[gcongr] theorem StableOrder.readBits_bound_mono
    {s s' : ℕ} {m m' : ℕ} {u u' : ℕ}
    (s_le : s ≤ s') (m_le : m ≤ m') (u_le : u ≤ u') :
    StableOrder.readBits s m u ≤
      StableOrder.readBits s' m' u' := by
  unfold StableOrder.readBits
  gcongr

@[gcongr] theorem StableOrder.logicalBits_bound_mono
    {D D' : ℕ} {j j' : ℕ} {m m' : ℕ} {s s' : ℕ} {s₀ s₀' : ℕ} {n₀ n₀' : ℕ} {α α' : ℕ} {β β' : ℕ} {γ γ' : ℕ} {η η' : ℕ} {θ θ' : ℕ} {t₁ t₁' : ℕ} {t₂ t₂' : ℕ}
    (D_le : D ≤ D') (j_le : j ≤ j') (m_le : m ≤ m') (s_le : s ≤ s') (s₀_le : s₀ ≤ s₀') (n₀_le : n₀ ≤ n₀') (α_le : α ≤ α') (β_le : β ≤ β') (γ_le : γ ≤ γ') (η_le : η ≤ η') (θ_le : θ ≤ θ') (t₁_le : t₁ ≤ t₁') (t₂_le : t₂ ≤ t₂') :
    StableOrder.logicalBits D j m s s₀ n₀ α β γ η θ t₁ t₂ ≤
      StableOrder.logicalBits D' j' m' s' s₀' n₀' α' β' γ' η' θ' t₁' t₂' := by
  unfold StableOrder.logicalBits
  gcongr

@[gcongr] theorem StableOrder.rawBits_bound_mono
    {d d' : ℕ} {j j' : ℕ} {m m' : ℕ} {s s' : ℕ} {s₀ s₀' : ℕ} {n₀ n₀' : ℕ} {η η' : ℕ} {t₁ t₁' : ℕ}
    (d_le : d ≤ d') (j_le : j ≤ j') (m_le : m ≤ m') (s_le : s ≤ s') (s₀_le : s₀ ≤ s₀') (n₀_le : n₀ ≤ n₀') (η_le : η ≤ η') (t₁_le : t₁ ≤ t₁') :
    StableOrder.rawBits d j m s s₀ n₀ η t₁ ≤
      StableOrder.rawBits d' j' m' s' s₀' n₀' η' t₁' := by
  unfold StableOrder.rawBits
  gcongr

end WilliamsSSE.Paper
