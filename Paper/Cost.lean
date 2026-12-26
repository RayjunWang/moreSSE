import Paper.Parameters

/-!
# Explicit size bounds for the enrollment map and the exchange

All estimates hold from the first security parameter. We use a common
polynomial envelope, including the padding in Section 22.2.
-/
set_option autoImplicit false
namespace SSEID.Params

variable (p : Params)

private theorem dim_bound : p.lam ≤ p.d ∧ p.d ≤ 4 * p.lam := by
  have := p.pos
  unfold d
  omega

private theorem bits_bound : p.lam ≤ p.b ∧ p.b ≤ 10 * p.lam := by
  have := p.pos
  unfold b
  omega

theorem dim_pow : p.d ≤ 2 ^ (2 * p.lam) := by
  have h := Nat.lt_two_pow_self (n := p.lam)
  have hl := p.pos
  rw [d, mul_comm 2 p.lam, pow_mul]
  nlinarith [Nat.mul_self_le_mul_self (show p.lam + 1 ≤ 2^p.lam by omega)]

theorem width_bounds : p.lam ≤ p.w ∧ p.w ≤ 22 * p.lam := by
  have := Nat.clog_le_of_le_pow p.dim_pow
  have := p.bits_bound
  unfold w
  omega

theorem field_bounds : p.lam ≤ p.g ∧ p.g ≤ 6 * p.lam := by
  have ha : 2 * p.d * (p.d - 1) ≤ 2 ^ (4*p.lam + 1) := by
    calc
      _ ≤ 2 * 2^(2*p.lam) * 2^(2*p.lam) :=
        Nat.mul_le_mul (Nat.mul_le_mul_left _ p.dim_pow) ((Nat.sub_le _ _).trans p.dim_pow)
      _ = _ := by rw [show 4*p.lam + 1 = 1 + 2*p.lam + 2*p.lam by omega,
        pow_add, pow_add, pow_one]
  have := Nat.clog_le_of_le_pow ha
  have := p.pos
  unfold g
  omega

theorem threshold_bounds : p.lam ^ 3 ≤ p.threshold ∧ p.threshold ≤ 357 * p.lam ^ 3 := by
  have hl := p.pos
  have h := p.dim_bound
  have hq : p.lam ≤ p.lam ^ 2 := by nlinarith
  have hc : 1 ≤ p.lam ^ 3 := Nat.one_le_pow _ _ hl
  have h₁ : p.lam ^ 3 ≤ p.lam * p.d ^ 2 := by
    rw [pow_succ, mul_comm]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h.1 _)
  have h₂ : p.d ^ 2 + 2 * p.d ≤ 24 * p.lam ^ 2 := by
    nlinarith [Nat.pow_le_pow_left h.2 2]
  have h₃ : p.lam * (p.d ^ 2 + 2 * p.d) ≤ p.lam * (24 * p.lam ^ 2) :=
    Nat.mul_le_mul_left _ h₂
  have h₄ := Nat.mul_le_mul_left (2 * p.lam) p.field_bounds.2
  have h₅ := Nat.mul_le_mul (Nat.mul_le_mul_left 2 p.bits_bound.2) (Nat.pow_le_pow_left h.2 2)
  unfold threshold m endpointBits
  constructor
  · exact h₁.trans (by rw [Nat.left_distrib]; omega)
  · nlinarith [Nat.mul_le_mul_left p.lam hq]

theorem threshold_strict {p p' : Params} (hlt : p.lam < p'.lam) :
    p.threshold < p'.threshold := by
  have hd : p.d ≤ p'.d := by unfold d; omega
  have hb : p.b < p'.b := by unfold b; omega
  have hg : p.g ≤ p'.g := by
    unfold g
    exact Nat.add_le_add hlt.le (Nat.clog_mono_right _
      (Nat.mul_le_mul (Nat.mul_le_mul_left _ hd) (Nat.sub_le_sub_right hd _)))
  have h₁ : p.m ≤ p'.m := by unfold m; gcongr
  have h₂ : p.endpointBits < p'.endpointBits := by
    have := p'.d_pos
    unfold endpointBits
    exact Nat.mul_lt_mul_of_lt_of_le (Nat.mul_lt_mul_of_pos_left hb (by decide))
      (Nat.pow_le_pow_left hd _) (by positivity)
  unfold threshold
  omega

theorem word_bounds : p.lam ^ 4 ≤ p.n ∧ p.n ≤ 640 * p.lam ^ 4 := by
  have h := p.dim_bound
  have hb := p.bits_bound
  unfold n steps
  constructor
  · calc
      _ = p.lam * p.lam ^ 2 * p.lam := by ring
      _ ≤ _ := Nat.mul_le_mul
        (Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left h.1 _)) hb.1
  · calc
      _ ≤ 2 * (2 * p.lam) * (4 * p.lam)^2 * (10 * p.lam) :=
        Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h.2 _)) hb.2
      _ = _ := by ring

theorem output_bound : p.q ≤ 688 * p.lam ^ 4 := by
  have hl := p.pos
  have hs : p.steps + 1 ≤ 3 * p.lam := by unfold steps; omega
  have he := Nat.mul_le_mul hs (Nat.pow_le_pow_left p.dim_bound.2 2)
  have h₃ : p.lam ^ 3 ≤ p.lam ^ 4 := Nat.pow_le_pow_right hl (by decide)
  unfold q
  nlinarith [p.word_bounds.2]

theorem view_bounds : p.lam ^ 5 ≤ p.viewBits ∧ p.viewBits ≤ 29216 * p.lam ^ 5 := by
  unfold viewBits
  constructor
  · rw [pow_succ, mul_comm]
    exact Nat.mul_le_mul p.width_bounds.1 (p.word_bounds.1.trans (Nat.le_add_right _ _))
  · exact (Nat.mul_le_mul p.width_bounds.2 (Nat.add_le_add p.word_bounds.2
      p.output_bound)).trans (by apply le_of_eq; ring)

theorem communication_bounds :
    p.lam ^ 6 ≤ p.sessionBits ∧ p.sessionBits ≤ 1207510 * p.lam ^ 6 := by
  have hl := p.pos
  have h₅ : p.lam ≤ p.lam ^ 5 := by
    simpa using (Nat.pow_le_pow_right hl (show 1 ≤ 5 by decide))
  have h₆ : p.lam ^ 5 ≤ p.lam ^ 6 := Nat.pow_le_pow_right hl (by decide)
  have ht : p.tau ≤ 2 * p.lam := by unfold tau; omega
  have hr : p.lam ≤ p.rounds ∧ p.rounds ≤ 6 * p.lam := by unfold rounds tau; omega
  have hk : p.k ≤ 29222 * p.lam ^ 5 := by unfold k; have := p.view_bounds.2; omega
  have hqw : 3 * p.q * p.w ≤ 45408 * p.lam ^ 5 :=
    (Nat.mul_le_mul (Nat.mul_le_mul_left 3 p.output_bound)
      p.width_bounds.2).trans (by apply le_of_eq; ring)
  have hv := p.view_bounds
  have hmid : p.lam ^ 5 ≤ 3*p.k + 3*p.q*p.w + 2 + 2*(p.viewBits + p.tau) ∧
      3*p.k + 3*p.q*p.w + 2 + 2*(p.viewBits + p.tau) ≤ 191512 * p.lam ^ 5 := by omega
  unfold sessionBits
  constructor
  · calc
      _ = p.lam * p.lam ^ 5 := by ring
      _ ≤ _ := (Nat.mul_le_mul hr.1 hmid.1).trans (Nat.le_add_left _ _)
  · have h := Nat.mul_le_mul hr.2 hmid.2
    rw [show 6 * p.lam * (191512 * p.lam ^ 5) = 1149072 * p.lam ^ 6 by ring] at h
    omega

end SSEID.Params
