import Paper.SharpInterpolate

/-! # A single entry modulus for all coordinates up to a given height -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Sharp
open Williams.PositiveDelay WilliamsSSE.Signed WilliamsSSE.Orders WilliamsSSE.Periods
open WilliamsSSE.Patterns WilliamsSSE.Orbits Matrix Finset
open scoped Fin.CommRing Fin.NatCast Classical
variable {m n d : ℕ} {P : Mat m n} {Q : Mat n m}
open WilliamsSSE.LocalTest WilliamsSSE.Differences Williams.StationaryTriangles
open LowPeriods
variable {j L h k : ℕ}

theorem power_period_dvd (j : ℕ) (b : 0 < j) :
    j ∣ period j := by
  have h := sufficient j 1 (by decide) b
  rwa [Nat.choose_one_right] at h

theorem common (a : j ≤ m) : period j ∣ m.factorial ^ 2 := by
  suffices t : ∀ s : Finset ℕ, s ⊆ j.primeFactors →
      (∏ p ∈ s, p^(j.factorization p + Nat.log p j)) ∣ m.factorial ^ 2 from t _ Subset.rfl
  intro s
  induction s using Finset.induction_on with
  | empty => simp
  | @insert p s hs ih =>
    intro u
    have v : s ⊆ j.primeFactors := Subset.trans (subset_insert p s) u
    obtain ⟨hp,_,hj⟩ := Nat.mem_primeFactors.mp (u (mem_insert_self p s))
    rw [prod_insert hs]
    refine Nat.Coprime.mul_dvd_of_dvd_of_dvd ?_ ?_ (ih v)
    · exact Nat.coprime_prod_right_iff.mpr fun q h =>
        Nat.coprime_pow_primes _ _ hp (Nat.prime_of_mem_primeFactors (v h)) (by
          rintro rfl;exact hs h)
    rw [pow_add,sq]
    have e : p^j.factorization p ∣ j := (hp.pow_dvd_iff_le_factorization hj).mpr le_rfl
    exact Nat.mul_dvd_mul (e.trans (Nat.dvd_factorial (Nat.pos_of_ne_zero hj) a))
      (Nat.dvd_factorial (pow_pos hp.pos _) ((Nat.pow_log_le_self p hj).trans a))

theorem period_bound (a : 0 < j) (b : j ≤ m) : period j ∣ Counting.index m + 1 := by
  rw [Counting.modulus]
  exact (common b).trans (pow_dvd_pow _ (by omega))

theorem standard {N : ℕ} (a : k+1 ≤ N) (R : Rect m n) (S : Rect n m) :
    atLevel k (SG.project a ((SG.rule N).cost R S)) =
    coordinate k (reduce (Counting.index N) R) (reduce (Counting.index N) S) := by
  have v := period_bound (Nat.succ_pos k) a
  rw [sgmod a (replace v R) (replace v S),read_rule]
  rfl

end WilliamsSSE.Paper.Sharp
end
