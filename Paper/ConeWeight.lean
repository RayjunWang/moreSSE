import SSE

/-! # Bounded generators for a single integral equation -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Cone
open Finset
open scoped Classical
variable {I J K : Type} [Fintype I] {n m b c k d : ℕ}
  {x y z : I → ℕ} {w : I → ℤ}


def value (w : I → ℤ) (x : I → ℕ) : ℤ := ∑ i, w i * x i

def unitAt (i : I) (b : ℕ) : I → ℕ := fun j => if i = j then b else 0

def Limit (x : I → ℕ) (k : ℕ) := ∀ i, x i ≤ k
def Bound (w : I → ℤ) (b : ℕ) := ∀ i, |w i| ≤ b

theorem unit_value (w : I → ℤ) (i : I) (n : ℕ) :
    value w (unitAt i n) = w i * n := by
  simp [value,unitAt,mul_ite]

theorem add_value (w : I → ℤ) (x y : I → ℕ) :
    value w (x+y) = value w x + value w y := by
  simp only [value,Pi.add_apply,Nat.cast_add,mul_add,sum_add_distrib]

theorem value_flip (w : I → ℤ) (x : I → ℕ) : value (-w) x = - value w x := by
  simp [value,sum_neg_distrib]

def singleCap (n b : ℕ) := 1+b+n*b*b

theorem balancing (h : value w x = 0) (p : Bound w b) (q : Fintype.card I ≤ n)
    {i : I} (g : singleCap n b < x i) (u : 0 < w i) :
    ∃ j, w j < 0 ∧ b < x j := by
  by_contra! e
  have t (j : I) : 0 ≤ w j * (x j:ℤ) + b*b := by
    by_cases a : w j < 0
    · have c := (abs_le.mp (p j)).1
      have d : (x j:ℤ) ≤ b := by exact_mod_cast e j a
      nlinarith [show (0:ℤ) ≤ x j by positivity]
    have b₀ : 0 ≤ w j := le_of_not_gt a
    positivity
  have l := single_le_sum (s:=univ) (f:=fun j => w j * (x j:ℤ) + b*b)
    (fun j _ => t j) (mem_univ i)
  rw [sum_add_distrib,show ∑ j, w j * (x j:ℤ) = 0 from h,
    zero_add,sum_const,card_univ,nsmul_eq_mul] at l
  have v : (x i:ℤ) ≤ w i * x i :=
    le_mul_of_one_le_left (by positivity) (by omega)
  have a : (Fintype.card I:ℤ) * ((b:ℤ)*b) ≤ (n:ℤ)*b*b := by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast q) (by positivity)
  have r : (n:ℤ)*b*b < x i := by
    unfold singleCap at g
    exact_mod_cast (show n*b*b < x i by omega)
  nlinarith [sq_nonneg (b:ℤ)]

end WilliamsSSE.Paper.Cone
end
