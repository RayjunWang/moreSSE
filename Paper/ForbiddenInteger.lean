import Paper.ForbiddenQuotient

/-! # Integer coefficients after clearing the common factor -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Forbidden
open Williams Williams.Rounding Williams.Crossing
variable {k m n j : ℕ} {a h x y : ℝ}
open Polynomial
local notation "S" => Rounding.S
local notation "P" => Polynomial ℝ
variable {p q u : Polynomial ℝ} {f g : Rounding.S}

def Whole (p : P) : Prop := IP (p:S)

theorem Whole.zero : Whole 0 := by
  rw [Whole,Polynomial.coe_zero]
  exact IP.zero

theorem Whole.one : Whole 1 := by
  rw [Whole,Polynomial.coe_one]
  exact IP.one

theorem Whole.neg (h : Whole p) : Whole (-p) := by
  rw [Whole,Polynomial.coe_neg]
  exact IP.neg h

theorem Whole.sub (h : Whole p) (e : Whole q) : Whole (p-q) := by
  rw [Whole,Polynomial.coe_sub]
  exact IP.sub h e

theorem Whole.add (h : Whole p) (e : Whole q) : Whole (p+q) := by
  rw [Whole,Polynomial.coe_add]
  exact IP.add h e

theorem Whole.mul (h : Whole p) (e : Whole q) : Whole (p*q) := by
  rw [Whole,Polynomial.coe_mul]
  exact IP.mul h e

theorem Whole.sum {ι : Type} [Fintype ι] (u : ι → P) (e : ∀ i, Whole (u i)) :
    Whole (∑ i, u i) := by
  classical
  suffices ∀ t : Finset ι, Whole (∑ i ∈ t, u i) from this _
  intro t
  induction t using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact Whole.zero
  | insert i s hi ih => rw [Finset.sum_insert hi]; exact (e i).add ih

theorem Whole.power (n : ℕ) : Whole (X^n) := by
  rw [Whole,Polynomial.coe_pow,Polynomial.coe_X]
  exact IP.pow _

theorem Whole.hub : Whole z := by
  have h : z = X+X := by unfold z series; rw [← one_add_one_eq_two,map_add,map_one,add_mul,one_mul]
  have e : Whole X := by simpa only [pow_one] using Whole.power 1
  rw [h]
  exact e.add e

theorem Whole.zpow (n : ℕ) : Whole (z^n) := by
  induction n with
  | zero => rw [pow_zero]; exact Whole.one
  | succ n ih => rw [pow_succ]; exact ih.mul Whole.hub

theorem Whole.divide (h : Whole (d*p)) : Whole p := by
  have hv : IP (d:S) := Whole.one.sub Whole.hub
  have c : PowerSeries.constantCoeff (d:S) = 1 := by simp [d,z,series]
  refine ⟨?_,p.natDegree+1,?_⟩
  · have u : IP ((d*p:P):S) := h
    apply Integral.quotient (Integral.one.sub u.int) hv.int c
    rw [Polynomial.coe_mul]
    ring
  · intro m hm
    rw [coeff_coe,coeff_eq_zero_of_natDegree_lt hm]

theorem Whole.delayed (h : j ≤ n) : Whole (C (r^j) * z^n) := by
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le h
  rw [pow_add,← mul_assoc,close]
  exact (Whole.power j).mul (Whole.zpow _)

theorem Whole.beta (h : 256 ≤ n) : Whole (C β * z^n) := Whole.delayed h

theorem Whole.delta (h : 512 ≤ n) : Whole (C δ * z^n) := Whole.delayed h

end WilliamsSSE.Paper.Forbidden
end
