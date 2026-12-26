import Paper.RatioSignGeometric

/-! # A sign delay linear in the bit bound on both maps -/
set_option autoImplicit false
namespace WilliamsSSE.Paper.RatioSign
open Matrix Williams Williams.PositiveDelay
variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  {C : Matrix I I ℤ} {D : Matrix J J ℤ} {Z : Matrix I J ℤ} {V : Matrix J I ℤ}
  {m n d u v q k l : ℕ}

theorem positive [Nonempty I] [Nonempty J]
    (hc : Bright C) (hd : Bright D) (hz : C * Z = Z * D)
    (hu : Z * V = C ^ (m+2)) (hv : V * Z = D ^ (m+2))
    (hb : 0 < d) (h : Balanced C D d)
    (hm : Lower (mag Z * mag V) ((2:ℤ)^u • C)) (p : Plus C Z) :
    let n := (u+u+1)*d^2
    Bright (C^(n+n) * Z) := by
  intro n
  have eq : C^(n+n) * Z = C^n * Z * D^n := by
    rw [Matrix.mul_assoc, ← intertwine hz, ← Matrix.mul_assoc, ← pow_add]
  by_contra a
  have g : ¬Uniform (C^n * Z * D^n) := by
    rw [← eq]
    rintro (f|f)
    · exact a f
    exact signs_exclusive hc p ⟨_,by rwa [Matrix.mul_neg]⟩
  have low := mag_product (C ^ n * Z * D ^ n) V
  rw [pair_step hz hu, mag_eq (hc.good.pow _)] at low
  have h1 := (geometric hc hd hb h (u+u+1) g).right (mag_good V)
  rw [Matrix.smul_mul] at h1
  have h2 := reverse_norm hc hd hz hv (by positivity) hm n
  have h3 := (low.scale (pow_nonneg (by decide : (0:ℤ) ≤ 2) (u+u+1))).trans (h1.trans h2)
  have h4 := hc.grows (n+n+2) m
  rw [show n+n+2+m=n+n+(m+2) by omega] at h4
  have h5 := h3.trans (h4.scale (sq_nonneg _))
  obtain ⟨i⟩ := ‹Nonempty I›
  have h6 := h5 i i
  simp only [Matrix.smul_apply,smul_eq_mul] at h6
  have hi : 0 < (C ^ (n+n+(m+2))) i i := hc.pow (n+n+(m+1)) i i
  apply (not_lt_of_ge h6)
  apply mul_lt_mul_of_pos_right _ hi
  rw [sq,← pow_add]
  exact pow_lt_pow_right₀ (by decide) (Nat.lt_succ_self _)

theorem criterion [Nonempty I] [Nonempty J]
    (hc : Bright C) (hd : Bright D) (w : Signed C D Z V m)
    (hb : 0 < d) (h : Balanced C D d)
    (hm : Linear.Height (mag Z * mag (V * C^2)) (2^u)) :
    let n := (u+u+1)*d^2
    Plus C Z ↔ Bright (C^(n+n) * Z) := by
  intro n
  have hu : Z * (V * C^2) = C ^ (m+2) := by rw [← Matrix.mul_assoc, w.first, ← pow_add]
  have hv : V * C^2 * Z = D ^ (m+2) := by
    rw [Matrix.mul_assoc, intertwine w.forward, ← Matrix.mul_assoc, w.second, ← pow_add]
  refine ⟨positive hc hd w.forward hu hv hb h (u:=u) ?_, fun q => ⟨_,q⟩⟩
  intro i j
  apply ((le_abs_self _).trans (hm i j)).trans
  rw [Nat.cast_pow,Nat.cast_ofNat,Matrix.smul_apply,smul_eq_mul]
  exact le_mul_of_one_le_right (by positivity) (hc i j)

end WilliamsSSE.Paper.RatioSign
