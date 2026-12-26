import Paper.ReductionCost

/-! # Choosing a different polynomial sampling accuracy for each exponent -/
set_option autoImplicit false
noncomputable section
namespace SSEID.Hill
open Game Binding Circuit Rates Finset
open scoped Classical
variable {X Y Z J : Type} {m n k d a b c : ℕ} {S : Code X}
open Filter

def accuracy (d n : ℕ) : ℚ := 1/((n:ℚ)+1)^d
def target (d n : ℕ) := 2*(n+1)*((n+1)^d)^2
def sampleLog (d n : ℕ) := Nat.clog 2 (target d n)

theorem poly_samples (d : ℕ) : Poly (fun n => 2^sampleLog d n) := by
  have t : Poly (target d) :=
    ((poly_const 2).mul (poly_offset 1)).mul (((poly_offset 1).pow d).pow 2)
  refine ((poly_const 2).mul t).of_bound fun n => ?_
  have q : 1 < target d n := by
    unfold target
    have := Nat.one_le_pow 2 ((n+1)^d) (by positivity)
    nlinarith
  have p : 0 < sampleLog d n := Nat.clog_pos (by decide) q
  have h := Nat.pow_pred_clog_lt_self (by decide : 1 < 2) q
  calc
    _ = 2 * 2^(sampleLog d n - 1) := by rw [← pow_succ',Nat.sub_add_cancel p]
    _ ≤ _ := Nat.mul_le_mul_left _ h.le

theorem enough_samples (d n : ℕ) :
    2*(n:ℚ) ≤ 2^(sampleLog d n)*(accuracy d n)^2 := by
  have h : 2*((n:ℚ)+1)*(((n:ℚ)+1)^d)^2 ≤ 2^sampleLog d n := by
    unfold sampleLog
    exact_mod_cast Nat.le_pow_clog (by decide : 1 < 2) (target d n)
  unfold accuracy
  rw [div_pow,one_pow,← mul_div_assoc,mul_one,le_div_iff₀ (by positivity)]
  exact le_trans (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)) h

theorem slack_small : Negligible (fun n => (slackError (n+3):ℝ)) := by
  have u := (geometric (r:=1/2) (by norm_num) (by norm_num) (fun n => n+3)
    (fun _ => by omega)).const_mul (c:=3) (by norm_num)
  simpa only [slackError,Rat.cast_div,Rat.cast_ofNat,Rat.cast_pow,div_pow,one_pow,
    mul_one_div] using u

theorem tunable {v : ℕ → ℝ} {b : ℕ → ℕ} (hv : ∀ n, 0 ≤ v n) (p : Poly b)
    (h : ∀ d, ∃ u, Negligible u ∧ ∀ n, v n ≤ (b n : ℝ) * (accuracy d n:ℝ) + u n) :
    Negligible v := by
  obtain ⟨e,g⟩ := p
  apply (negligible_iff hv).2
  intro k hk
  obtain ⟨u,nu,y⟩ := h (e+(k+1))
  filter_upwards [g,(negligible_iff nu.1).1 nu (k+1) (by omega),eventually_ge_atTop (1:ℕ)]
    with n hn un hn'
  have a : (b n:ℝ) ≤ ((n:ℝ)+1)^e :=
    (show (b n:ℝ) ≤ (n:ℝ)^e by exact_mod_cast hn).trans
      (pow_le_pow_left₀ (by positivity) (by linarith) _)
  have t : (b n:ℝ)*(accuracy (e+(k+1)) n:ℝ) ≤ 1/((n:ℝ)+1)^(k+1) := by
    apply (mul_le_mul_of_nonneg_right a (by unfold accuracy;positivity)).trans
    unfold accuracy
    push_cast
    rw [pow_add]
    field_simp
    exact le_rfl
  rw [abs_of_nonneg (hv n)]
  have bnd : 1/((n:ℝ)+1)^(k+1) + 1/((n:ℝ)+1)^(k+1) ≤ 1/((n:ℝ)+1)^k := by
    have m : (1:ℝ) ≤ n := by exact_mod_cast hn'
    rw [pow_succ]
    field_simp
    linarith
  exact (lt_of_le_of_lt (y n) (add_lt_add_of_le_of_lt t
    ((le_abs_self _).trans_lt un))).trans_le bnd

end SSEID.Hill
end
