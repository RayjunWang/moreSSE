import Paper.StableLag

/-! # Monotonicity of the size estimates for lattices and comparisons -/
set_option autoImplicit false
namespace WilliamsSSE.Paper

@[gcongr] theorem Forms.workBits_bound_mono
    {s s' : ℕ} {a a' : ℕ}
    (s_le : s ≤ s') (a_le : a ≤ a') :
    Forms.workBits s a ≤
      Forms.workBits s' a' := by
  unfold Forms.workBits
  gcongr

@[gcongr] theorem Forms.gridBits_bound_mono
    {s s' : ℕ} {a a' : ℕ}
    (s_le : s ≤ s') (a_le : a ≤ a') :
    Forms.gridBits s a ≤
      Forms.gridBits s' a' := by
  unfold Forms.gridBits
  gcongr

@[gcongr] theorem Forms.traceBits_bound_mono
    {s s' : ℕ} {a a' : ℕ}
    (s_le : s ≤ s') (a_le : a ≤ a') :
    Forms.traceBits s a ≤
      Forms.traceBits s' a' := by
  unfold Forms.traceBits
  gcongr

@[gcongr] theorem Forms.sizeBits_bound_mono
    {n n' : ℕ} {r r' : ℕ} {t t' : ℕ}
    (n_le : n ≤ n') (r_le : r ≤ r') (t_le : t ≤ t') :
    Forms.sizeBits n r t ≤
      Forms.sizeBits n' r' t' := by
  unfold Forms.sizeBits
  gcongr

@[gcongr] theorem Pivot.inverseBits_bound_mono
    {m m' : ℕ} {t t' : ℕ}
    (m_le : m ≤ m') (t_le : t ≤ t') :
    Pivot.inverseBits m t ≤
      Pivot.inverseBits m' t' := by
  unfold Pivot.inverseBits
  gcongr

@[gcongr] theorem Frames.correctedBits_bound_mono
    {r r' : ℕ} {a a' : ℕ} {k k' : ℕ}
    (r_le : r ≤ r') (a_le : a ≤ a') (k_le : k ≤ k') :
    Frames.correctedBits r a k ≤
      Frames.correctedBits r' a' k' := by
  unfold Frames.correctedBits
  gcongr

@[gcongr] theorem Forms.digitBits_bound_mono
    {a a' : ℕ}
    (a_le : a ≤ a') :
    Forms.digitBits a ≤
      Forms.digitBits a' := by
  unfold Forms.digitBits
  gcongr

@[gcongr] theorem Comparisons.length_bound_mono
    {u u' : ℕ}
    (u_le : u ≤ u') :
    Comparisons.length u ≤
      Comparisons.length u' := by
  unfold Comparisons.length
  gcongr

@[gcongr] theorem Forms.capBits_bound_mono
    {n n' : ℕ} {a a' : ℕ}
    (n_le : n ≤ n') (a_le : a ≤ a') :
    Forms.capBits n a ≤
      Forms.capBits n' a' := by
  unfold Forms.capBits
  gcongr

@[gcongr] theorem Forms.dualBits_bound_mono
    {s s' : ℕ} {a a' : ℕ}
    (s_le : s ≤ s') (a_le : a ≤ a') :
    Forms.dualBits s a ≤
      Forms.dualBits s' a' := by
  unfold Forms.dualBits
  gcongr

@[gcongr] theorem Frames.kernelBits_bound_mono
    {m m' : ℕ} {t t' : ℕ}
    (m_le : m ≤ m') (t_le : t ≤ t') :
    Frames.kernelBits m t ≤
      Frames.kernelBits m' t' := by
  unfold Frames.kernelBits
  gcongr

@[gcongr] theorem Forms.tupleBits_bound_mono
    {s s' : ℕ} {n n' : ℕ} {a a' : ℕ}
    (s_le : s ≤ s') (n_le : n ≤ n') (a_le : a ≤ a') :
    Forms.tupleBits s n a ≤
      Forms.tupleBits s' n' a' := by
  unfold Forms.tupleBits
  gcongr

@[gcongr] theorem Comparisons.degree_bound_mono
    {u u' : ℕ}
    (u_le : u ≤ u') :
    Comparisons.degree u ≤
      Comparisons.degree u' := by
  unfold Comparisons.degree WilliamsSSE.SG.cutoffAt
  gcongr

@[gcongr] theorem Local.transitionBits_bound_mono
    {n n' : ℕ} {r r' : ℕ} {t t' : ℕ}
    (n_le : n ≤ n') (r_le : r ≤ r') (t_le : t ≤ t') :
    Local.transitionBits n r t ≤
      Local.transitionBits n' r' t' := by
  unfold Local.transitionBits
  gcongr

@[gcongr] theorem Forms.limitBits_bound_mono
    {s s' : ℕ} {n n' : ℕ} {a a' : ℕ}
    (s_le : s ≤ s') (n_le : n ≤ n') (a_le : a ≤ a') :
    Forms.limitBits s n a ≤
      Forms.limitBits s' n' a' := by
  unfold Forms.limitBits
  dsimp only
  gcongr

@[gcongr] theorem Frames.choiceBits_bound_mono
    {m m' : ℕ} {n n' : ℕ} {r r' : ℕ} {t t' : ℕ}
    (m_le : m ≤ m') (n_le : n ≤ n') (r_le : r ≤ r') (t_le : t ≤ t') :
    Frames.choiceBits m n r t ≤
      Frames.choiceBits m' n' r' t' := by
  unfold Frames.choiceBits
  gcongr

@[gcongr] theorem Comparisons.stateBits_bound_mono
    {u u' : ℕ}
    (u_le : u ≤ u') :
    Comparisons.stateBits u ≤
      Comparisons.stateBits u' := by
  unfold Comparisons.stateBits
  gcongr

@[gcongr] theorem Local.roomBits_bound_mono
    {n n' : ℕ} {r r' : ℕ} {a a' : ℕ}
    (n_le : n ≤ n') (r_le : r ≤ r') (a_le : a ≤ a') :
    Local.roomBits n r a ≤
      Local.roomBits n' r' a' := by
  unfold Local.roomBits
  dsimp only
  gcongr

@[gcongr] theorem Frames.matrixBits_bound_mono
    {s s' : ℕ} {r r' : ℕ} {t t' : ℕ}
    (s_le : s ≤ s') (r_le : r ≤ r') (t_le : t ≤ t') :
    Frames.matrixBits s r t ≤
      Frames.matrixBits s' r' t' := by
  unfold Frames.matrixBits
  gcongr

@[gcongr] theorem Local.envelopeBits_bound_mono
    {n n' : ℕ} {r r' : ℕ} {a a' : ℕ} {b b' : ℕ}
    (n_le : n ≤ n') (r_le : r ≤ r') (a_le : a ≤ a') (b_le : b ≤ b') :
    Local.envelopeBits n r a b ≤
      Local.envelopeBits n' r' a' b' := by
  unfold Local.envelopeBits
  gcongr

@[gcongr] theorem Frames.denominatorBits_bound_mono
    {s s' : ℕ} {r r' : ℕ} {t t' : ℕ}
    (s_le : s ≤ s') (r_le : r ≤ r') (t_le : t ≤ t') :
    Frames.denominatorBits s r t ≤
      Frames.denominatorBits s' r' t' := by
  unfold Frames.denominatorBits
  gcongr

@[gcongr] theorem Local.totalBits_bound_mono
    {s s' : ℕ} {n n' : ℕ} {a a' : ℕ} {b b' : ℕ} {c c' : ℕ}
    (s_le : s ≤ s') (n_le : n ≤ n') (a_le : a ≤ a') (b_le : b ≤ b') (c_le : c ≤ c') :
    Local.totalBits s n a b c ≤
      Local.totalBits s' n' a' b' c' := by
  unfold Local.totalBits
  dsimp only
  gcongr

@[gcongr] theorem Frames.budget_bound_mono
    {s s' : ℕ} {r r' : ℕ} {t t' : ℕ}
    (s_le : s ≤ s') (r_le : r ≤ r') (t_le : t ≤ t') :
    Frames.budget s r t ≤
      Frames.budget s' r' t' := by
  unfold Frames.budget
  gcongr

@[gcongr] theorem Frames.localBits_bound_mono
    {s s' : ℕ} {r r' : ℕ} {t t' : ℕ}
    (s_le : s ≤ s') (r_le : r ≤ r') (t_le : t ≤ t') :
    Frames.localBits s r t ≤
      Frames.localBits s' r' t' := by
  unfold Frames.localBits
  gcongr

@[gcongr] theorem Frames.endBits_bound_mono
    {s s' : ℕ} {r r' : ℕ} {t t' : ℕ} {k k' : ℕ}
    (s_le : s ≤ s') (r_le : r ≤ r') (t_le : t ≤ t') (k_le : k ≤ k') :
    Frames.endBits s r t k ≤
      Frames.endBits s' r' t' k' := by
  unfold Frames.endBits
  gcongr

@[gcongr] theorem Frames.cycleBits_bound_mono
    {s s' : ℕ} {r r' : ℕ} {t t' : ℕ} {k k' : ℕ}
    (s_le : s ≤ s') (r_le : r ≤ r') (t_le : t ≤ t') (k_le : k ≤ k') :
    Frames.cycleBits s r t k ≤
      Frames.cycleBits s' r' t' k' := by
  unfold Frames.cycleBits
  gcongr

end WilliamsSSE.Paper
