import Paper.ExplicitReadSize

/-! # Filling a finite table without an oracle for small instances -/
set_option autoImplicit false
section
namespace WilliamsSSE.Paper.Machine.Bit.Explicit
open Polynomial
open ShortLag (digits)
variable {R : Type} {k n m i j s t T x y a b c d h z : ℕ} {P : Polynomial ℕ}
  {M : Device R k} {u v : Point R k}

def run (M : Device R k) : ℕ → Point R k → Point R k
  | 0, p => p
  | i+1, p => match M.step p with
    | none => p
    | some q => run M i q

theorem run_eq (p : Track M m t u v) (q : M.step v = none) (h : t ≤ a) :
    run M a u = v := by
  induction p generalizing a with
  | nil =>
    cases a with
    | zero => rfl
    | succ a => rw [run,q]
  | cons _ e _ ih =>
    cases a with
    | zero => omega
    | succ a =>
      rw [run,e]
      exact ih q (Nat.le_of_succ_le_succ h)

abbrev Index (T : ℕ) := Fin (2^(T+1))

def idx (T c : ℕ) : Index T :=
  ⟨c % 2^(T+1),Nat.mod_lt _ (by positivity)⟩

theorem idx_val (p : Read x n c y) (h : n ≤ T) : (idx T c).val = c :=
  Nat.mod_eq_of_lt (p.bounds.2.trans_le
    (Nat.pow_le_pow_right (by decide) (Nat.succ_le_succ h)))

/-- The table on short strings is obtained by a prescribed finite simulation. -/
def table (M : Device R k) (a : ℕ) (i : Index T) : Bool :=
  decide ((run M a (M.start (restore i.val 0))).2 0 = 0)

theorem table_eq (p : Read x n c 0) (h : n ≤ T) (w : Track M m t (M.start x) v)
    (e : M.step v = none) (b : t ≤ a) :
    table M a (idx T c) = true ↔ v.2 0 = 0 := by
  rw [table,idx_val p h,p.original,run_eq w e b,decide_eq_true_iff]

end WilliamsSSE.Paper.Machine.Bit.Explicit
end
