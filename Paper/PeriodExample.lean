import Paper.PeriodPaths

/-!
# A return at six without an orbit of least period six
-/
set_option autoImplicit false
namespace WilliamsSSE.Paper.PeriodEstimate
open Matrix Signed

def mixed : Mat 3 3 := !![0,1,0; 0,0,1; 1,1,0]
def mixedTwo : Mat 3 3 := !![0,0,1; 1,1,0; 0,1,1]
def mixedThree : Mat 3 3 := !![1,1,0; 0,1,1; 1,1,1]

theorem mixed_square : mixed^2 = mixedTwo := by
  rw [sq]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [mul_apply,Fin.sum_univ_three,mixed,mixedTwo]

theorem mixed_cube : mixed^3 = mixedThree := by
  rw [pow_succ,mixed_square]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [mul_apply,Fin.sum_univ_three,mixed,mixedTwo,mixedThree]

theorem mixed_six : trace (mixed^6) = 5 := by
  rw [show 6 = 3*2 by rfl,pow_mul,mixed_cube,sq]
  simp [trace,diag_apply,Fin.sum_univ_three,mixedThree]

theorem mixed_count : tally mixed 6 6 = 0 := by
  have a : Nat.properDivisors 6 = {1,2,3} := by decide
  have b : Nat.properDivisors 3 = {1} := by decide
  have c : Nat.properDivisors 2 = {1} := by decide
  have d : Nat.properDivisors 1 = ∅ := by decide
  have one (k : ℕ) : tally mixed (k+1) 1 = 0 := by
    rw [tally,d,pow_one]
    simp [mixed,trace,diag_apply,Fin.sum_univ_three]
  have two : tally mixed 5 2 = 2 := by
    rw [tally,c,mixed_square]
    simp [one,trace,diag_apply,Fin.sum_univ_three,mixedTwo]
  have three : tally mixed 5 3 = 3 := by
    rw [tally,b,mixed_cube]
    simp [one,trace,diag_apply,Fin.sum_univ_three,mixedThree]
  rw [tally,a,mixed_six]
  simp [one,two,three]

theorem return_example : trace (mixed^6) = 5 ∧ orbits mixed 6 = 0 ∧
    ¬ ∃ x : (Conjugacy.edgeGraph mixed).X, Conjugacy.LeastPeriod x 6 := by
  refine ⟨mixed_six,by rw [orbits,mixed_count,Nat.zero_div],?_⟩
  rw [← Conjugacy.occurs,← tally_eq _ 6 _ le_rfl,mixed_count]
  exact Nat.lt_irrefl _

end WilliamsSSE.Paper.PeriodEstimate
