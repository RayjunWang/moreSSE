import Paper.GyrationSeries

/-!
# Reindexing the sum from doubled periods to divisors of a given period
-/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.SignGyration
open Finset WilliamsSSE.Orbits WilliamsSSE.Periods
open WilliamsSSE.Signed (Mat)
variable {N d m n : ℕ}

def bitSum (s : ℕ → ℕ) (j : Fin N) : ℕ :=
  ∑ k ∈ range N, if 2^(k+1) ∣ j.val+1 then s ((j.val+1)/2^(k+1)) else 0

theorem odd_zero (s : ℕ → ℕ) (j : Fin N) (odd : ¬ 2 ∣ j.val+1) : bitSum s j = 0 := by
  refine sum_eq_zero (fun k _ => if_neg ?_)
  intro h
  exact odd ((dvd_pow_self 2 (Nat.succ_ne_zero k)).trans h)

theorem select (s : ℕ → ℕ) (j : Fin N) (a : ℕ) (ha : 0 < a) :
    (∑ i : Fin N, s (i.val+1) •
      (if a*(i.val+1) = j.val+1 then Orbits.half (j.val+1) else 0)) =
    (if a ∣ j.val+1 then s ((j.val+1)/a) else 0) • Orbits.half (j.val+1) := by
  by_cases h : a ∣ j.val+1
  · let d := (j.val+1)/a
    have eq : a*d=j.val+1 := Nat.mul_div_cancel' h
    have dp : d ≠ 0 := by intro e; rw [e,mul_zero] at eq; omega
    have de : d ≤ j.val+1 := Nat.div_le_self _ _
    let b : Fin N := ⟨d-1,by omega⟩
    have c : b.val+1=d := Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr dp)
    rw [sum_eq_single b, if_pos h]
    · rw [c,if_pos eq]
    · intro i _ ne
      have z : a*(i.val+1) ≠ j.val+1 := by
        intro t
        have v := Nat.eq_of_mul_eq_mul_left ha (t.trans eq.symm)
        exact ne (Fin.ext (by omega))
      rw [if_neg z,smul_zero]
    · simp
  rw [if_neg h,zero_smul]
  refine sum_eq_zero (fun i _ => ?_)
  rw [if_neg (fun e => h ⟨i.val+1,e.symm⟩),smul_zero]

theorem total (s : ℕ → ℕ) (j : Fin N) :
    (∑ i : Fin N, s (i.val+1) • (SG.sign N (i.val+1) j)) =
      bitSum s j • Orbits.half (j.val+1) := by
  simp_rw [sign_entry,Finset.smul_sum]
  rw [sum_comm,bitSum,Finset.sum_smul]
  exact sum_congr rfl (fun k _ => select s j _ (by positivity))

end WilliamsSSE.Paper.SignGyration
end
