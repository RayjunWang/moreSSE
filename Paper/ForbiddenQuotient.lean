import Paper.ForbiddenNorm

/-! # A polynomial divided difference at the hub radius -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Forbidden
open Williams Williams.Rounding Williams.Crossing
variable {k m n j : ℕ} {a h x y : ℝ}
open Polynomial
local notation "S" => Rounding.S
local notation "P" => Polynomial ℝ
variable {p q u : Polynomial ℝ} {f g : Rounding.S}

def diff (n : ℕ) : P := -(C (r^n) * geom 2 n)

theorem diff_eq (n : ℕ) : d * diff n = X^n - C (r^n) := by
  rw [diff,mul_neg,mul_left_comm,geom_d,mul_sub,close]
  ring

theorem diff_short (n : ℕ) : Ends n (diff n) := ((Ends.geom _ _).const _).neg

theorem diff_size (n : ℕ) : Fits (diff n) ((n:ℝ)*R^n) := by
  unfold diff geom
  rw [Finset.mul_sum]
  apply Fits.neg
  suffices ∀ i ∈ Finset.range n, Fits (C (r^n) * series 2 ^ i) (R^n) by
    simpa only [Finset.card_range] using Fits.sum _ _ this
  intro i hi
  obtain ⟨l,hl⟩ := Nat.exists_eq_add_of_le (Finset.mem_range.mp hi).le
  rw [hl,pow_add r,map_mul,mul_comm (C _),mul_assoc,show series 2=z from rfl,close]
  apply ((Fits.const (pow_nonneg rp.le l)).mul (Fits.power i)).relax
  rw [pow_add,mul_comm _ (R^i)]
  have := Rp
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ rp.le hrR.le _) (by positivity)

theorem diff_bound (g : Data k) (hn : 2*k ≤ n) (en : n ≤ 2*(2*k)) :
    Fits (diff n) (6*b*r^(2*k)) := by
  apply (diff_size n).relax
  have u : (n:ℝ) ≤ 2*b := by
    rw [← g.exact]
    exact_mod_cast en
  have t := (pow_le_pow_of_le_one Rp.le Rlt.le hn).trans g.pow
  exact (mul_le_mul u t (pow_nonneg Rp.le _) (by have := bp; positivity)).trans
    (le_of_eq (by ring))

end WilliamsSSE.Paper.Forbidden
end
