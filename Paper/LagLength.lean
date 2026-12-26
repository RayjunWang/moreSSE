import Paper.LagBounded

/-! # Explicit binary input size with one digit for zero -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.ShortLag
open Matrix Williams Williams.Components
variable {A B : Square} {b n k : ℕ}

def digits (v : ℕ) := Nat.log 2 v + 1

def size (A : Square) := digits A.1 + ∑ i, ∑ j, digits (A.2 i j)

theorem order (A : Square) : Fintype.card (Fin A.1) ≤ size A := by
  unfold size
  have t (i : Fin A.1) : 1 ≤ ∑ j, digits (A.2 i j) :=
    (Nat.succ_pos _).trans_le
      (Finset.single_le_sum (f:=fun j => digits (A.2 i j)) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ i))
  have h := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => t i)
  apply le_trans _ (Nat.le_add_left _ _)
  simpa using h

theorem input (a : size A≤n) (i j : Fin A.1) : A.2 i j ≤ 2^n := by
  let f := fun x y => digits (A.2 x y)
  have l : f i j ≤ ∑ y, f i y := Finset.single_le_sum (fun _ _ => Nat.zero_le _)
    (Finset.mem_univ j)
  have t : (∑ y, f i y) ≤ ∑ x, ∑ y, f x y := Finset.single_le_sum
    (f:=fun x => ∑ y, f x y) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  have h : f i j ≤ n := (l.trans t).trans ((Nat.le_add_left _ _).trans a)
  exact (Nat.lt_pow_succ_log_self (b:=2) (by decide) _).le.trans
    (Nat.pow_le_pow_right (by decide) h)

def polynomial (n : ℕ) := bits n n

def Witness (A B : Square) (b : ℕ) (p : Prop) :=
  ∃ (d : ℕ) (X : Matrix (Fin A.1) (Fin B.1) ℕ) (Y : Matrix (Fin B.1) (Fin A.1) ℕ),
    0<d ∧ d≤2^b ∧ Lag A.2 B.2 X Y d ∧ (p → ∃ a, Action.Word A.2 B.2 (X*B.2^a))

end WilliamsSSE.Paper.ShortLag
end
