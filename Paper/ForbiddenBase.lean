import Paper.ForbiddenTest

/-! # Source side and the three rows of the commutator -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Forbidden
open Williams Williams.Rounding Williams.Crossing
variable {k m n j : ℕ} {a h y : ℝ}
open Polynomial
local notation "S" => Rounding.S
local notation "P" => Polynomial ℝ
variable {p q u : Polynomial ℝ} {f g : Rounding.S}
open Matrix
local notation "I" => Fin 3
local notation "M" => Matrix I I S
local notation "PM" => Matrix I I P
local notation "G" => (Matrix I I S)ˣ
local notation "W" => I → S
local notation "V" => I → ℝ
local notation "N" => (2*k)

def source (g : Data k) : Side k where
  U := 1
  u := fun _ => 1
  v := fun _ => 0
  c := 0
  split := by intro i; simp [Matrix.one_apply]
  lo := by intro; norm_num
  hi := by intro; norm_num
  enter := by
    intro i
    rw [mul_one]
    have hk := g.large
    exact Whole.beta (by omega)
  integer := by
    intro i j
    rw [Matrix.one_apply]
    split
    · exact Whole.one
    · exact Whole.zero
  low := by intro i j; simp only [sub_self,Matrix.zero_apply,Polynomial.coe_zero]; exact Deep.zero _
  high := by intro i j; rw [sub_self,Matrix.zero_apply]; exact Ends.zero _
  stop := fun _ => Ends.zero _
  budget := by intro i; simp
  charge := by
    intro i j
    rw [sub_self,Matrix.zero_apply,Matrix.zero_apply,zero_mul]
    exact Fits.zero le_rfl
  cost := by
    intro i
    have := bp
    have := rp
    exact Fits.zero (by positivity)

def block (k : ℕ) : PM := !![X^(2*k)+X^(4*k), X^(3*k), 0;
  -(X^(3*k)), -(X^(2*k)), 0; 0,0,0]

def U (k : ℕ) : PM := 1 + block k

def rowValue (k : ℕ) : V :=
  ![1+r^(2*k)+r^(4*k)+r^(3*k),1-r^(2*k)-r^(3*k),1]

def divided (k : ℕ) : I → P :=
  ![diff (2*k)+diff (4*k)+diff (3*k),-diff (3*k)-diff (2*k),0]

def counts : Matrix I I ℝ := !![2,1,0;1,1,0;0,0,0]

theorem dev (k : ℕ) : U k - 1 = block k := add_sub_cancel_left _ _

theorem rows (k : ℕ) (i : I) :
    ∑ j, U k i j = C (rowValue k i) + d * divided k i := by
  fin_cases i <;>
    simp [U,block,rowValue,divided,Matrix.one_apply,Fin.sum_univ_three,
      mul_add,mul_sub,diff_eq] <;> ring

theorem count_le (i : I) : ∑ j, counts i j ≤ 3 := by
  fin_cases i <;> norm_num [counts,Fin.sum_univ_succ]

end WilliamsSSE.Paper.Forbidden
end
