import Paper.BinaryCheckerPrint

/-!
# Decoding fields with a bounded search for the low power of two
-/
set_option autoImplicit false
namespace WilliamsSSE.Paper.Machine.Bit.BinaryChecker
open BoundedRun Tapes
open ShortLag (digits)

def step (z : ℕ) : ℕ × ℕ :=
  let w := 2 ^ Nat.findGreatest (fun i => z % 2^i = 0) (Nat.log 2 z)
  let u := z / w / 2
  (u % w,u / w)

theorem least_bit (z : ℕ) :
    Nat.findGreatest (fun i => z % 2^i = 0) (Nat.log 2 z) = z.factorization 2 := by
  by_cases h : z = 0
  · subst z
    simp
  have spec (i : ℕ) : z % 2^i = 0 ↔ i ≤ z.factorization 2 :=
    Nat.dvd_iff_mod_eq_zero.symm.trans (Nat.prime_two.pow_dvd_iff_le_factorization h)
  apply le_antisymm
  · exact (spec _).mp (Nat.findGreatest_spec (P := fun i => z % (2^i) = 0)
      (Nat.zero_le _) ((spec 0).mpr (Nat.zero_le _)))
  have k := (spec _).mpr (le_refl (z.factorization 2))
  have g := Nat.le_of_dvd (Nat.pos_of_ne_zero h) (Nat.dvd_of_mod_eq_zero k)
  exact Nat.le_findGreatest ((Nat.le_log_iff_pow_le (by decide : 1 < 2) h).mpr g) k

theorem step_eq (z : ℕ) : step z = (Binary.head z,Binary.tail z) := by
  rw [step,least_bit]
  rfl

def scan : ℕ → ℕ → List ℕ × ℕ
  | 0,z => ([],z)
  | n+1,z =>
    let b := step z
    let t := scan n b.2
    (b.1 :: t.1,t.2)

theorem scan_eq (n z : ℕ) :
    scan n z = (List.ofFn (Binary.Format.fields n z),Binary.drop z n) := by
  induction n generalizing z with
  | zero => simp [scan,Binary.drop]
  | succ n ih =>
    have e : (fun i : Fin n => Binary.Format.fields (n+1) z i.succ) =
        Binary.Format.fields n (Binary.tail z) :=
      funext (fun i => congrArg Binary.head (Binary.Format.tail_drop z i.val).symm)
    rw [scan,step_eq]
    dsimp only
    rw [ih,List.ofFn_succ,e,Binary.Format.tail_drop]
    rfl

end WilliamsSSE.Paper.Machine.Bit.BinaryChecker
