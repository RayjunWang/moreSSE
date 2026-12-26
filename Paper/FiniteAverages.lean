import Paper.Commitment
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! # Uniform expectation and iteration on product spaces -/
set_option autoImplicit false
noncomputable section
namespace SSEID.Hill
open Game Binding Finset
open scoped Classical
variable {X Y U V J : Type} [Fintype X] [Fintype Y] [Fintype U] [Fintype V] [Fintype J]
   {m n k d t : ℕ}

theorem right_avg (f : X → ℚ) (c : ℚ) :
    avg (fun x => f x * c) = avg f * c := by simp only [mul_comm _ c,avg_mul]

theorem avg_sum (f : X → J → ℚ) :
    avg (fun x => ∑ j, f x j) = ∑ j, avg (fun x => f x j) := by
  simp only [avg_value]
  simp only [div_eq_mul_inv,← sum_mul]
  rw [sum_comm]

theorem avg_exists [Nonempty X] (f : X → ℚ) : ∃ x, avg f ≤ f x := by
  obtain ⟨x,_,h⟩ := exists_max_image univ f univ_nonempty
  exact ⟨x,avg_bound fun z => h z (mem_univ _)⟩

theorem avg_exists_abs [Nonempty X] (f : X → ℚ) : ∃ x, |avg f| ≤ |f x| := by
  obtain ⟨x,_,h⟩ := exists_max_image univ (fun x => |f x|) univ_nonempty
  exact ⟨x,avg_abs fun z => h z (mem_univ _)⟩

theorem avg_abs_le (f : X → ℚ) : |avg f| ≤ avg (fun x => |f x|) := by
  rw [avg_value,avg_value,abs_div,abs_of_nonneg (Nat.cast_nonneg (Fintype.card X) : (0:ℚ) ≤ _)]
  exact div_le_div_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) (by positivity)

theorem avg_weight (f : X → ℚ) (x : X) :
    avg (fun y => hit (y = x) * f y) = f x / Fintype.card X := by
  simp [avg_value,hit,ite_mul]

theorem avg_self (x : X) : avg (fun y => hit (y = x)) = 1 / Fintype.card X := by
  simpa using avg_weight (fun _ => 1) x

theorem avg_zero_mean [Nonempty X] (f : X → ℚ) :
    avg (fun x => f x - avg f) = 0 := by rw [avg_sub,avg_const,sub_self]

theorem avg_factor [DecidableEq J] (f : J → X → ℚ) :
    avg (fun v : J → X => ∏ i, f i (v i)) = ∏ i, avg (f i) := by
  rw [avg_value,← Fintype.prod_sum f]
  simp only [avg_value,prod_div_distrib,prod_const,card_univ,
    Fintype.card_fun,Nat.cast_pow]

theorem avg_product (f : X → ℚ) (g : Y → ℚ) :
    avg (fun x => avg (fun y => f x * g y)) = avg f * avg g := by
  simp only [avg_mul,right_avg]

theorem avg_shift (a : Vec n) (f : Vec n → ℚ) :
    avg (fun v => f (v + a)) = avg f := avg_perm (Equiv.addRight a) _

theorem update_avg [DecidableEq J] [Nonempty X] (i : J) (f : (J → X) → ℚ) :
    avg f = avg (fun x => avg fun z => f (Function.update x i z)) := by
  let e : (J → X) × X ≃ (J → X) × X := {
    toFun := fun a => (Function.update a.1 i a.2,a.1 i)
    invFun := fun a => (Function.update a.1 i a.2,a.1 i)
    left_inv := by rintro ⟨x,y⟩; simp
    right_inv := by rintro ⟨x,y⟩; simp }
  have u := avg_perm e (fun p => f p.1)
  rw [avg_pair,avg_pair (fun p => f p.1)] at u
  simp only [avg_const] at u
  exact u.symm

end SSEID.Hill
end
