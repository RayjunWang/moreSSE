import Paper.FormatTest

/-! # Field bounds for malformed strings before the size comparison -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Machine.Binary.Format
open Polynomial
open ShortLag (digits)
variable {m n x y z : ℕ}

theorem head_le (y : ℕ) : head y ≤ y :=
  (Nat.mod_le _ _).trans ((Nat.div_le_self ..).trans (Nat.div_le_self ..))

theorem rest_le (y : ℕ) : rest y ≤ y := (drop_le ..).trans (tail_le y)

theorem field_le (y n : ℕ) (i : Fin n) : fields n y i ≤ y :=
  (head_le _).trans (drop_le ..)

theorem width_bound {u : ℕ} (h : u ≤ y) : digits u ≤ y+1 :=
  Nat.succ_le_succ ((Nat.log_le_self _ _).trans h)

theorem matrix_bound (h : x ≤ y) : ShortLag.size (parsed x) ≤ (y+1)^3 := by
  rw [size_parsed]
  have e := (head_le x).trans h
  have b (i : Fin (head x * head x)) :
      digits (fields _ (tail x) i) ≤ y+1 :=
    width_bound ((field_le ..).trans ((tail_le _).trans h))
  have z : 1 + head x * head x ≤ (y+1)^2 := by
    have w := Nat.mul_le_mul e e
    rw [pow_two,add_mul,mul_add,one_mul,mul_one]
    omega
  calc
    _ ≤ y+1 + ∑ _i : Fin (head x * head x), (y+1) :=
      Nat.add_le_add (width_bound e) (Finset.sum_le_sum (fun i _ => b i))
    _ = (1+head x*head x)*(y+1) := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        smul_eq_mul,add_mul,one_mul]
    _ ≤ _ := by rw [pow_succ];exact Nat.mul_le_mul_right _ z

theorem counter_bits (y : ℕ) : size (pair y) ≤ 2^(3*digits y+1) := by
  have d : (y+1)^3 ≤ 2^(3*digits y) := by
    rw [Nat.mul_comm, pow_mul]
    exact Nat.pow_le_pow_left (fits y) _
  have s := matrix_bound (tail_le y)
  have t := matrix_bound ((rest_le _).trans (tail_le y))
  rw [pow_succ, Nat.mul_two]
  exact Nat.add_le_add (s.trans d) (t.trans d)

end WilliamsSSE.Paper.Machine.Binary.Format
end
