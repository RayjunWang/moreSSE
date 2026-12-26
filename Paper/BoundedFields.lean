import Paper.BoundedLog
import Paper.FormatPair

/-!
# Reading the field width, payload and suffix by primitive recursion
-/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Machine.Bit.BoundedRun
open Primrec
open ShortLag (digits)

theorem valuation : Primrec fun n : ℕ => n.factorization 2 := by
  have p : PrimrecRel (fun n i : ℕ => n % (2^i) = 0) :=
    Primrec.eq.comp (nat_mod.comp fst (raise_prim.comp (Primrec.const 2) snd)) (Primrec.const 0)
  refine (nat_findGreatest Primrec.id p).of_eq ?_
  intro n
  by_cases h : n = 0
  · subst n
    simp
  have spec (i : ℕ) : n % 2^i = 0 ↔ i ≤ n.factorization 2 :=
    Nat.dvd_iff_mod_eq_zero.symm.trans (Nat.prime_two.pow_dvd_iff_le_factorization h)
  apply le_antisymm
  · exact (spec _).mp (Nat.findGreatest_spec (P := fun i => n % (2^i) = 0)
      (Nat.zero_le n) ((spec 0).mpr (Nat.zero_le _)))
  exact Nat.le_findGreatest (Nat.factorization_le_of_le_pow (by
    exact (Nat.lt_two_pow_self (n := n)).le)) ((spec _).mpr le_rfl)

theorem width_primitive : Primrec Binary.width :=
  raise_prim.comp (Primrec.const 2) valuation

theorem body_primitive : Primrec Binary.body :=
  nat_div.comp (nat_div.comp Primrec.id width_primitive) (Primrec.const 2)

theorem head_primitive : Primrec Binary.head :=
  nat_mod.comp body_primitive width_primitive

theorem tail_primitive : Primrec Binary.tail :=
  nat_div.comp body_primitive width_primitive

theorem drop_primitive : Primrec₂ Binary.drop := by
  have h : Primrec fun x : ℕ × ℕ => (Binary.tail)^[x.2] x.1 :=
    nat_iterate (h := fun _ => Binary.tail) snd fst (tail_primitive.comp snd).to₂
  refine h.of_eq ?_
  rintro ⟨y,k⟩
  change Binary.tail^[k] y = Binary.drop y k
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply',ih,Binary.drop]

end WilliamsSSE.Paper.Machine.Bit.BoundedRun
end
