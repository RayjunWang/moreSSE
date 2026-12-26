import Paper.FibreLoss
import Mathlib.Data.Nat.Log

/-! # Rounding the information in a fibre and its eligible bits -/
set_option autoImplicit false
noncomputable section
namespace SSEID.Hill
open Game Binding Finset
open scoped Classical
variable {X Y U V J : Type} [Fintype X] [Fintype Y] [Fintype U] [Fintype V] [Fintype J]
   {m n k d t : ℕ}

def scale (f : Vec n → Vec n) (x : Vec n) := Nat.log 2 (multiplicity f (f x))
def first (f : Vec n → Vec n) (x : Vec n) := n - (scale f x+1)
def more (f : Vec n → Vec n) (i : Fin (n+2)) (x : Vec n) : ℕ :=
  if eligible f i.val x then 1 else 0

theorem size_fibre (f : Vec n → Vec n) (x : Vec n) : multiplicity f (f x) ≤ 2^n := by
  unfold multiplicity
  rw [← vec_card]
  exact card_le_univ _

theorem scale_le (f : Vec n → Vec n) (x : Vec n) : scale f x ≤ n := by
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < (2:ℕ))).mp
    ((Nat.pow_log_le_self 2 (multiplicity_pos f x).ne').trans (size_fibre f x))

theorem scale_upper (f : Vec n → Vec n) (x : Vec n) :
    multiplicity f (f x) * 2^(first f x) ≤ 2^n := by
  by_cases a : scale f x + 1 ≤ n
  · refine (Nat.mul_le_mul_right _ (Nat.lt_pow_succ_log_self (by decide : 1 < 2)
      (multiplicity f (f x))).le).trans ?_
    change 2^(scale f x + 1) * 2^(n - (scale f x+1)) ≤ 2^n
    rw [← pow_add,Nat.add_sub_of_le a]
  rw [first,Nat.sub_eq_zero_of_le (le_of_not_ge a),pow_zero,mul_one]
  exact size_fibre f x

theorem more_le (f : Vec n → Vec n) (i : Fin (n+2)) (x : Vec n) : more f i x ≤ 1 := by
  unfold more
  split <;> omega

theorem weight_lower (f : Vec n → Vec n) (x : Vec n) :
    n+1 ≤ first f x + ∑ i : Fin (n+2), more f i x := by
  let a := scale f x + 2
  let s : Fin a ↪ Fin (n+2) := Fin.castLEEmb (Nat.add_le_add_right (scale_le f x) _)
  have b (j : Fin a) : more f (s j) x = 1 := by
    have l : (s j).val ≤ scale f x + 1 := Nat.le_of_lt_succ j.isLt
    have r := Nat.pow_log_le_self 2 (multiplicity_pos f x).ne'
    refine if_pos (le_trans (Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) l) ?_)
    rw [pow_succ',scale]
    exact Nat.mul_le_mul_left _ r
  have q : a ≤ ∑ i, more f i x := by
    have r := sum_le_sum_of_subset_of_nonneg (f:=fun i => more f i x)
      (subset_univ (univ.map s)) (fun _ _ _ => Nat.zero_le _)
    simpa only [sum_map,b,sum_const,card_univ,Fintype.card_fin,smul_eq_mul,mul_one] using r
  unfold a at q
  unfold first
  omega

end SSEID.Hill
end
