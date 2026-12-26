import Paper.ForbiddenTail

/-! # Polynomial bounds in the weighted norm -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Forbidden
open Williams Williams.Rounding Williams.Crossing
variable {k m n j : ℕ} {a h x y : ℝ}
open Polynomial
local notation "S" => Rounding.S
local notation "P" => Polynomial ℝ
variable {p q u : Polynomial ℝ} {f g : Rounding.S}

def Fits (p : P) (a : ℝ) : Prop := Size R a (p:S)

theorem Fits.relax (l : Fits p x) (h : x ≤ y) : Fits p y := Size.relax l h

theorem Fits.zero (h : 0 ≤ x) : Fits 0 x := by
  rw [Fits,Polynomial.coe_zero]
  exact Size.zero h

theorem Fits.add (l : Fits p x) (g : Fits q y) : Fits (p+q) (x+y) := by
  intro n
  rw [Polynomial.coe_add]
  exact (norm_add Rp.le _ _ _).trans (add_le_add (l n) (g n))

theorem Fits.sub (l : Fits p x) (g : Fits q y) : Fits (p-q) (x+y) := by
  rw [Fits,Polynomial.coe_sub]
  exact Size.sub Rp.le l g

theorem Fits.neg (l : Fits p x) : Fits (-p) x := by
  rw [Fits,Polynomial.coe_neg]
  exact Size.neg l

theorem Fits.mul (l : Fits p x) (g : Fits q y) : Fits (p*q) (x*y) := by
  rw [Fits,Polynomial.coe_mul]
  exact Size.mul Rp.le l g

theorem Fits.power (n : ℕ) : Fits (X^n) (R^n) := by
  rw [Fits,Polynomial.coe_pow,Polynomial.coe_X]
  exact Size.xpow Rp.le _

theorem Fits.const (h : 0 ≤ x) : Fits (C x) x := by
  rw [Fits,Polynomial.coe_C]
  simpa only [abs_of_nonneg h] using Perron.size_const R x

theorem Fits.zpower (n : ℕ) : Fits (z^n) ((2*R)^n) := by
  rw [z_pow,mul_pow]
  exact (Fits.const (by positivity)).mul (Fits.power _)

theorem Fits.entry (l : Fits p x) (j : ℕ) : |p.coeff j| * r^j ≤ x := by
  have h : Rounding.entry R (p:S) j ≤ Rounding.norm R j (p:S) :=
    Finset.single_le_sum (fun i _ => entry_pos Rp.le (p:S) i)
      (Finset.mem_range.mpr (Nat.lt_succ_self j))
  rw [Rounding.entry,coeff_coe] at h
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ rp.le hrR.le _) (abs_nonneg _)).trans
    (h.trans (l j))

theorem Fits.sum {α : Type} (s : Finset α) (u : α → P)
    (h : ∀ i ∈ s, Fits (u i) x) : Fits (∑ i ∈ s, u i) (s.card*x) := by
  classical
  induction s using Finset.induction with
  | empty => simp only [Finset.sum_empty, Finset.card_empty, Nat.cast_zero, zero_mul]; exact Fits.zero le_rfl
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi,Finset.card_insert_of_notMem hi,Nat.cast_succ,add_mul,
      one_mul,add_comm _ x]
    exact (h i (Finset.mem_insert_self _ _)).add
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

end WilliamsSSE.Paper.Forbidden
end
