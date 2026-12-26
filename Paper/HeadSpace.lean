import Paper.HeadEncode

/-! # The work head stays inside the binary length -/
set_option autoImplicit false
section
namespace WilliamsSSE.Paper.Machine.Bit.Tapes
open Polynomial
open ShortLag (digits)
open Explicit (oddBit)
variable {R Q : Type} {k n m i j s t T x y a b c d h z : ℕ} {P : Polynomial ℕ}
  {M : Device R k} {u v : Point R k}

theorem height_bounds (x : ℕ) : x < 2^(enc x).pos ∧
    (x ≠ 0 → (enc x).pos ≤ digits x) := by
  induction x using Nat.strong_induction_on with
  | h x ih =>
    by_cases h : x = 0
    · subst x
      rw [enc_empty]
      exact ⟨zero_lt_one,fun e => (e rfl).elim⟩
    obtain ⟨a,b⟩ := ih (x/2) (by omega)
    rw [enc_add h]
    change x < 2^((enc (x/2)).pos+1) ∧ (x ≠ 0 → (enc (x/2)).pos+1 ≤ digits x)
    rw [pow_succ]
    refine ⟨by omega,fun _ => ?_⟩
    apply Nat.succ_le_succ
    by_cases e : x/2=0
    · rw [e,enc_empty]; exact Nat.zero_le _
    apply (b e).trans
    rw [digits,Nat.le_log_iff_pow_le (by decide) h,pow_succ]
    have q := Nat.pow_log_le_self 2 e
    omega

theorem pos_le (h : x ≤ 2^n-1) : (enc x).pos ≤ n := by
  by_cases v : x=0
  · rw [v,enc_empty];exact Nat.zero_le _
  apply (height_bounds x).2 v |>.trans
  have e : 0 < (2:ℕ)^n := by positivity
  have u := Nat.pow_log_le_self 2 v
  exact (Nat.pow_lt_pow_iff_right (by decide : 1 < (2:ℕ))).mp
    (u.trans_lt (show x < 2^n by omega))

theorem exact_pos (v : x ≠ 0) : (enc x).pos = digits x := by
  apply Nat.le_antisymm ((height_bounds _).2 v)
  exact (Nat.pow_lt_pow_iff_right (by decide : 1 < (2:ℕ))).mp
    ((Nat.pow_log_le_self 2 v).trans_lt (height_bounds x).1)

end WilliamsSSE.Paper.Machine.Bit.Tapes
end
