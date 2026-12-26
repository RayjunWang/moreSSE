import Paper.BoundsLocal

/-! # Monotonicity of the size estimates for orbit delays -/
set_option autoImplicit false
namespace WilliamsSSE.Paper

@[gcongr] theorem Orbit.powered_bound_mono
    {d d' : ℕ} {a a' : ℕ} {t t' : ℕ}
    (d_le : d ≤ d') (a_le : a ≤ a') (t_le : t ≤ t') :
    Orbit.powered d a t ≤
      Orbit.powered d' a' t' := by
  unfold Orbit.powered
  gcongr

@[gcongr] theorem Orbit.exponentBits_bound_mono
    {d d' : ℕ} {a a' : ℕ} {b b' : ℕ} {c c' : ℕ} {s s' : ℕ}
    (d_le : d ≤ d') (a_le : a ≤ a') (b_le : b ≤ b') (c_le : c ≤ c') (s_le : s ≤ s') :
    Orbit.exponentBits d a b c s ≤
      Orbit.exponentBits d' a' b' c' s' := by
  unfold Orbit.exponentBits
  gcongr

@[gcongr] theorem Orbit.feeBits_bound_mono
    {u u' : ℕ} {d d' : ℕ}
    (u_le : u ≤ u') (d_le : d ≤ d') :
    Orbit.feeBits u d ≤
      Orbit.feeBits u' d' := by
  unfold Orbit.feeBits
  gcongr

@[gcongr] theorem Orbit.inverseBits_bound_mono
    {u u' : ℕ} {d d' : ℕ}
    (u_le : u ≤ u') (d_le : d ≤ d') :
    Orbit.inverseBits u d ≤
      Orbit.inverseBits u' d' := by
  unfold Orbit.inverseBits
  gcongr

@[gcongr] theorem Orbit.dataBits_bound_mono
    {e e' : ℕ} {d d' : ℕ} {a a' : ℕ} {b b' : ℕ} {c c' : ℕ}
    (e_le : e ≤ e') (d_le : d ≤ d') (a_le : a ≤ a') (b_le : b ≤ b') (c_le : c ≤ c') :
    Orbit.dataBits e d a b c ≤
      Orbit.dataBits e' d' a' b' c' := by
  unfold Orbit.dataBits
  dsimp only
  gcongr

@[gcongr] theorem Orbit.detBits_bound_mono
    {e e' : ℕ} {d d' : ℕ} {a a' : ℕ}
    (e_le : e ≤ e') (d_le : d ≤ d') (a_le : a ≤ a') :
    Orbit.detBits e d a ≤
      Orbit.detBits e' d' a' := by
  unfold Orbit.detBits
  gcongr

@[gcongr] theorem Orbit.radBits_bound_mono
    {d d' : ℕ} {a a' : ℕ}
    (d_le : d ≤ d') (a_le : a ≤ a') :
    Orbit.radBits d a ≤
      Orbit.radBits d' a' := by
  unfold Orbit.radBits
  gcongr

@[gcongr] theorem Orbit.width_bound_mono
    {d d' : ℕ} {a a' : ℕ}
    (d_le : d ≤ d') (a_le : a ≤ a') :
    Orbit.width d a ≤
      Orbit.width d' a' := by
  unfold Orbit.width
  gcongr

@[gcongr] theorem Orbit.rangeCost_bound_mono
    {d d' : ℕ} {a a' : ℕ} {b b' : ℕ} {t t' : ℕ}
    (d_le : d ≤ d') (a_le : a ≤ a') (b_le : b ≤ b') (t_le : t ≤ t') :
    Orbit.rangeCost d a b t ≤
      Orbit.rangeCost d' a' b' t' := by
  unfold Orbit.rangeCost
  gcongr

@[gcongr] theorem Orbit.intervalBits_bound_mono
    {u u' : ℕ} {d d' : ℕ}
    (u_le : u ≤ u') (d_le : d ≤ d') :
    Orbit.intervalBits u d ≤
      Orbit.intervalBits u' d' := by
  unfold Orbit.intervalBits
  gcongr

@[gcongr] theorem Orbit.recoveryBits_bound_mono
    {u u' : ℕ} {d d' : ℕ}
    (u_le : u ≤ u') (d_le : d ≤ d') :
    Orbit.recoveryBits u d ≤
      Orbit.recoveryBits u' d' := by
  unfold Orbit.recoveryBits
  gcongr

@[gcongr] theorem Orbit.blockBits_bound_mono
    {u u' : ℕ} {d d' : ℕ}
    (u_le : u ≤ u') (d_le : d ≤ d') :
    Orbit.blockBits u d ≤
      Orbit.blockBits u' d' := by
  unfold Orbit.blockBits
  gcongr

@[gcongr] theorem Orbit.rangeBits_bound_mono
    {d d' : ℕ} {a a' : ℕ}
    (d_le : d ≤ d') (a_le : a ≤ a') :
    Orbit.rangeBits d a ≤
      Orbit.rangeBits d' a' := by
  unfold Orbit.rangeBits
  gcongr

@[gcongr] theorem Orbit.specBits_bound_mono
    {e e' : ℕ} {d d' : ℕ} {a a' : ℕ}
    (e_le : e ≤ e') (d_le : d ≤ d') (a_le : a ≤ a') :
    Orbit.specBits e d a ≤
      Orbit.specBits e' d' a' := by
  unfold Orbit.specBits
  dsimp only
  gcongr

@[gcongr] theorem Orbit.inputWidth_bound_mono
    {d d' : ℕ} {a a' : ℕ} {b b' : ℕ}
    (d_le : d ≤ d') (a_le : a ≤ a') (b_le : b ≤ b') :
    Orbit.inputWidth d a b ≤
      Orbit.inputWidth d' a' b' := by
  unfold Orbit.inputWidth
  gcongr

@[gcongr] theorem Orbit.waitingBits_bound_mono
    {u u' : ℕ} {d d' : ℕ}
    (u_le : u ≤ u') (d_le : d ≤ d') :
    Orbit.waitingBits u d ≤
      Orbit.waitingBits u' d' := by
  unfold Orbit.waitingBits
  gcongr

@[gcongr] theorem Orbit.recordBits_bound_mono
    {e e' : ℕ} {d d' : ℕ} {a a' : ℕ}
    (e_le : e ≤ e') (d_le : d ≤ d') (a_le : a ≤ a') :
    Orbit.recordBits e d a ≤
      Orbit.recordBits e' d' a' := by
  unfold Orbit.recordBits
  gcongr

@[gcongr] theorem Orbit.timeBits_bound_mono
    {d d' : ℕ} {B B' : ℕ} {q q' : ℕ} {h h' : ℕ} {a a' : ℕ} {b b' : ℕ} {c c' : ℕ}
    (d_le : d ≤ d') (B_le : B ≤ B') (q_le : q ≤ q') (h_le : h ≤ h') (a_le : a ≤ a') (b_le : b ≤ b') (c_le : c ≤ c') :
    Orbit.timeBits d B q h a b c ≤
      Orbit.timeBits d' B' q' h' a' b' c' := by
  unfold Orbit.timeBits
  dsimp only
  gcongr

@[gcongr] theorem Orbit.scalarBits_bound_mono
    {e e' : ℕ} {d d' : ℕ} {a a' : ℕ} {b b' : ℕ}
    (e_le : e ≤ e') (d_le : d ≤ d') (a_le : a ≤ a') (b_le : b ≤ b') :
    Orbit.scalarBits e d a b ≤
      Orbit.scalarBits e' d' a' b' := by
  unfold Orbit.scalarBits
  gcongr

@[gcongr] theorem Orbit.phaseBits_bound_mono
    {d d' : ℕ} {e e' : ℕ} {a a' : ℕ} {b b' : ℕ}
    (d_le : d ≤ d') (e_le : e ≤ e') (a_le : a ≤ a') (b_le : b ≤ b') :
    Orbit.phaseBits d e a b ≤
      Orbit.phaseBits d' e' a' b' := by
  unfold Orbit.phaseBits
  gcongr

@[gcongr] theorem Orbit.parameter_bound_mono
    {d d' : ℕ} {a a' : ℕ} {b b' : ℕ}
    (d_le : d ≤ d') (a_le : a ≤ a') (b_le : b ≤ b') :
    Orbit.parameter d a b ≤
      Orbit.parameter d' a' b' := by
  unfold Orbit.parameter
  gcongr

@[gcongr] theorem Orbit.stageBits_bound_mono
    {d d' : ℕ} {a a' : ℕ} {b b' : ℕ}
    (d_le : d ≤ d') (a_le : a ≤ a') (b_le : b ≤ b') :
    Orbit.stageBits d a b ≤
      Orbit.stageBits d' a' b' := by
  unfold Orbit.stageBits
  gcongr

@[gcongr] theorem Orbit.polynomial_bound_mono
    {d d' : ℕ} {a a' : ℕ} {b b' : ℕ}
    (d_le : d ≤ d') (a_le : a ≤ a') (b_le : b ≤ b') :
    Orbit.polynomial d a b ≤
      Orbit.polynomial d' a' b' := by
  unfold Orbit.polynomial
  gcongr

end WilliamsSSE.Paper
