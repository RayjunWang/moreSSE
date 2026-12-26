import Paper.ClippedOperations
import Paper.ExplicitRun

/-!
# Primitive recursion for the exact binary length and time allowance
-/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Machine.Bit.BoundedRun
open Primrec
open ShortLag (digits)
variable {Q : Type} {k t m : ℕ}

theorem logarithm : Primrec (Nat.log 2) := by
  have p : PrimrecRel (fun x i : ℕ => 2^i ≤ x) :=
    nat_le.comp (raise_prim.comp (Primrec.const 2) snd) fst
  refine (nat_findGreatest Primrec.id p).of_eq ?_
  intro n
  by_cases h : n = 0
  · subst n
    simp
  apply le_antisymm
  · apply (Nat.le_log_iff_pow_le (by decide : 1 < 2) h).mpr
    exact Nat.findGreatest_spec (P := fun i => 2^i ≤ n) (Nat.zero_le n)
      (by rw [pow_zero]; omega)
  exact Nat.le_findGreatest (Nat.log_le_self _ _) (Nat.pow_log_le_self _ h)

theorem digits_primitive : Primrec digits := nat_add.comp logarithm (Primrec.const 1)

def limit (x : ℕ) := 2^((digits x+2)^digits (digits x+2))

theorem limit_primitive : Primrec limit := by
  have p := nat_add.comp digits_primitive (Primrec.const 2)
  exact raise_prim.comp (Primrec.const 2) (raise_prim.comp p (digits_primitive.comp p))

theorem push_primitive : Primrec₂ Binary.push := by
  have p : Primrec fun x : ℕ × ℕ => 2^digits x.1 :=
    raise_prim.comp (Primrec.const 2) (digits_primitive.comp fst)
  exact nat_mul.comp p (nat_add.comp (Primrec.const 1) (nat_mul.comp (Primrec.const 2)
    (nat_add.comp fst (nat_mul.comp p snd))))

end WilliamsSSE.Paper.Machine.Bit.BoundedRun
end
