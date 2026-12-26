import Paper.SearchTime
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Data.Fin.Tuple.Basic

/-! # Reading one entry of a matrix or vertex by its position -/
set_option autoImplicit false
namespace WilliamsSSE.Paper.Address
variable {q k m n N s : ℕ} {α : Type}

def digit (q : ℕ) : ℕ → ℕ → ℕ
  | 0, x => x % q
  | i+1, x => digit q i (x/q)

theorem quotient (q i x : ℕ) : digit q i x = (x/q^i) % q := by
  induction i generalizing x with
  | zero => simp [digit]
  | succ i ih => rw [digit,ih,Nat.div_div_eq_div_mul,pow_succ']

theorem bound (i x : ℕ) (h : 0 < q) : digit q i x < q := by
  rw [quotient]
  exact Nat.mod_lt _ h

def pack (q : ℕ) : (k : ℕ) → (Fin k → Fin q) → ℕ
  | 0, _ => 0
  | k+1, f => (f 0).val + q * pack q k (Fin.tail f)

theorem limit (f : Fin k → Fin q) : pack q k f < q^k := by
  induction k with
  | zero => simp [pack]
  | succ k ih =>
    have h := Nat.mul_le_mul_left q (ih (Fin.tail f))
    rw [Nat.mul_succ] at h
    rw [pack,pow_succ']
    have p := (f 0).isLt
    omega

def label (q k : ℕ) (f : Fin k → Fin q) : Fin (q^k) := ⟨pack q k f,limit f⟩

theorem read (f : Fin k → Fin q) (i : Fin k) : digit q i.val (pack q k f) = (f i).val := by
  induction k with
  | zero => exact Fin.elim0 i
  | succ k ih =>
    have p := (f 0).isLt
    cases i using Fin.cases with
    | zero =>
      rw [Fin.val_zero,pack,digit,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt p]
    | succ i =>
      rw [Fin.val_succ,pack,digit,Nat.add_mul_div_left _ _ (by omega : 0 < q),
        Nat.div_eq_of_lt p,zero_add]
      exact ih (Fin.tail f) i

end WilliamsSSE.Paper.Address
