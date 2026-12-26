import Paper.LowLocalSum

/-! # Strict and weak comparisons on finite linear orders -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.LowPeriods
open Williams.PositiveDelay WilliamsSSE.Signed WilliamsSSE.Orders WilliamsSSE.Periods
open WilliamsSSE.Patterns WilliamsSSE.Orbits Matrix Finset
open scoped Fin.CommRing Fin.NatCast Classical
variable {m n d : ℕ} {P : Mat m n} {Q : Mat n m}
open Second
variable {A B C : Type}

theorem yes_and (p q : Prop) : yes (p ∧ q)=yes p * yes q := by
  by_cases h : p <;> simp [yes,h]

theorem yes_or {p q : Prop} (h : p → ¬q) : yes (p ∨ q) = yes p + yes q := by
  by_cases a : p
  · simp [yes,a,h a]
  simp [yes,a]

theorem yes_false : yes False = 0 := yes_not id
theorem yes_true : yes True = 1 := yes_of trivial

theorem sum_yes [Fintype A] (p : A → Prop) (f : A → ℤ) :
    (∑ x, yes (p x) * f x) = ∑ x, if p x then f x else 0 := by
  simp [yes,ite_mul]

theorem sum_only [Fintype A] (i : A) (f : A → ℤ) :
    (∑ x, yes (i=x) * f x) = f i := by
  rw [sum_yes]
  exact Fintype.sum_ite_eq _ _

theorem sum_at [Fintype A] (i : A) : (∑ x, yes (i=x)) = 1 := by
  simpa only [mul_one] using sum_only i (fun _ => 1)

theorem sum_equal [Fintype A] (i : A) (v : ℤ) : (∑ x, yes (i=x)*v) = v :=
  sum_only i (fun _ => v)

theorem sum_num [Fintype A] (f : ℤ) : (∑ _ : A, f) = (Fintype.card A : ℤ)*f := by
  rw [sum_const,card_univ,nsmul_eq_mul]

theorem relabel [Fintype A] [Fintype B] (e : A ≃ B) (f : B → B → ℤ) :
    (∑ i, ∑ j, f (e i) (e j)) = ∑ i, ∑ j, f i j := by
  rw [← Equiv.sum_comp e (fun i => ∑ j, f i j)]
  exact sum_congr rfl fun i _ => Equiv.sum_comp e _

theorem pair_split [Fintype A] [Fintype B] (f : A → A → ℤ) (g : B → B → ℤ) :
    (∑ i : A × B, ∑ j : A × B, f i.1 j.1 * g i.2 j.2) =
    (∑ i, ∑ j, f i j)*(∑ i, ∑ j, g i j) := by
  simp only [Fintype.sum_prod_type,sum_mul]
  simp only [mul_sum]
  apply sum_congr rfl; intro i _
  exact sum_comm

theorem twice_choose (r : ℤ) : 2 * chooseTwo r = r*(r-1) := by
  have e := choose_sum r (-r)
  rw [add_neg_cancel,choose_negative,show chooseTwo 0 = 0 by decide] at e
  linear_combination -e

variable [LinearOrder A]

theorem yes_lt (i j : A) : yes (i<j) + yes (j < i) = 1 - yes (i=j) := by
  rcases lt_trichotomy i j with h|h|h
  · simp [yes,h,h.ne,h.not_gt]
  · simp [yes,h]
  simp [yes,h,h.ne',h.not_gt]

theorem count_less (A : Type) [Fintype A] [LinearOrder A] :
    (∑ i : A, ∑ j, yes (i<j)) = chooseTwo (Fintype.card A) := by
  have e : (∑ i : A, ∑ j, (yes (i<j) + yes (j < i))) =
      ∑ i : A, ∑ j, (1-yes (i=j)) := by simp only [yes_lt]
  have t : (∑ i : A, ∑ j, yes (j < i)) = ∑ i : A, ∑ j, yes (i<j) := sum_comm
  simp only [sum_add_distrib,sum_sub_distrib,t,sum_at,sum_num,mul_one] at e
  rw [← two_mul,← mul_sub_one,← twice_choose] at e
  omega

theorem count_le (A : Type) [Fintype A] [LinearOrder A] :
    (∑ i : A, ∑ j, yes (i≤j)) = chooseTwo (Fintype.card A+1) := by
  have e (x y : A) : yes (x≤y) = yes (x<y)+yes (x=y) := by
    rw [le_iff_lt_or_eq,yes_or (fun h => h.ne)]
  simp only [e,sum_add_distrib,sum_at,sum_num,mul_one,count_less,choose_step]

end WilliamsSSE.Paper.LowPeriods
end
