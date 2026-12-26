import Paper.LowTriSum

/-! # Counting triples with strict, weak and repeated labels -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.LowPeriods
open Williams.PositiveDelay WilliamsSSE.Signed WilliamsSSE.Orders WilliamsSSE.Periods
open WilliamsSSE.Patterns WilliamsSSE.Orbits Matrix Finset
open scoped Fin.CommRing Fin.NatCast Classical
variable {m n d : ℕ} {P : Mat m n} {Q : Mat n m}
open Second
variable {A B C : Type}
variable {r s : ℕ}

def rise (x y z : Fin r) := yes (x < y ∧ y < z)
def sameLow (x y z : Fin r) := yes (x=y ∧ x < z)
def sameHigh (x y z : Fin r) := yes (y=z ∧ x < y)
def sameAll (x y z : Fin r) := yes (x=y ∧ y=z)

def triple (n : ℕ) := tri (rise (r:=n))

theorem low_count (r : ℕ) : tri (sameLow (r:=r)) = chooseTwo r := by
  rw [tri]
  have h (x : Fin r) : (∑ y, ∑ z, sameLow x y z) = ∑ z, yes (x<z) := by
    rw [sum_comm]
    exact sum_congr rfl fun z _ => by simp only [sameLow,yes_and,sum_equal]
  simp only [h,count_less,Fintype.card_fin]

theorem high_count (r : ℕ) : tri (sameHigh (r:=r)) = chooseTwo r := by
  simp only [tri,sameHigh,yes_and,sum_equal,count_less,Fintype.card_fin]

theorem all_count (r : ℕ) : tri (sameAll (r:=r)) = r := by
  simp only [tri,sameAll,yes_and,← mul_sum,sum_at,mul_one,sum_num,Fintype.card_fin]

theorem five_cases (x y z : Fin r) :
    yes (x < y) = rise x y z + rise x z y + rise z x y +
      sameLow x z y + sameHigh x y z := by
  by_cases h : x < y
  · rcases lt_trichotomy z x with a|a|a
    · simp [rise,sameLow,sameHigh,yes,h,a,a.ne',a.not_gt,(a.trans h).not_gt,(a.trans h).ne']
    · simp [rise,sameLow,sameHigh,yes,h,a,h.ne',h.not_gt]
    rcases lt_trichotomy z y with b|b|b
    · simp [rise,sameLow,sameHigh,yes,h,a,a.ne,a.not_gt,b,b.ne',b.not_gt]
    · simp [rise,sameLow,sameHigh,yes,h,b,h.ne,h.not_gt]
    simp [rise,sameLow,sameHigh,yes,h,a,a.ne,a.not_gt,b,b.ne,b.not_gt]
  have d : ¬(x < z ∧ z < y) := fun p => h (p.1.trans p.2)
  simp [rise,sameLow,sameHigh,yes,h,d]

theorem triple_equation (r : ℕ) : 6*(triple r+chooseTwo r) = (r:ℤ)^3-r := by
  have e := tri_eq (fun x y z : Fin r => five_cases x y z)
  rw [tri_plus,tri_plus,tri_plus,tri_plus,tri_yz rise,tri_zxy rise,
    tri_yz sameLow,low_count,high_count] at e
  have h : tri (fun x y _ : Fin r => yes (x < y)) = (r:ℤ)*chooseTwo r := by
    simp only [tri,sum_num,Fintype.card_fin,← mul_sum,count_less]
  rw [h] at e
  unfold triple
  linear_combination -2*e + ((r:ℤ)+1) * twice_choose (r:ℤ)

end WilliamsSSE.Paper.LowPeriods
end
