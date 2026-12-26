import Paper.CoefficientBasis

/-! # Least modulus, including level one -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Coefficients
open Williams Williams.Restriction Williams.Restriction.Stable
open Williams.Restriction.Truncation Williams.Layer
open Layers Residues Polynomial
open scoped Fin.CommRing Fin.NatCast
variable {N q : ℕ} {h : 0 < N} {f g : Polynomial ℤ}

theorem common_pos (m : ℕ) : 0 < common m := by
  apply Finset.prod_pos
  intro p e
  exact pow_pos (mem_primes.mp e).1.pos _

theorem common_two (b : 2 ≤ N) : 2 ≤ common N := by
  have u : 2 ∣ common N := dvd_trans (dvd_mul_right 2 (radical 2))
    (all_bound (by decide : 0 < 2) b)
  exact Nat.le_of_dvd (common_pos N) u

theorem minimum (b : 2 ≤ N) :
    IsLeast {q : ℕ | 2 ≤ q ∧ Function.Bijective (arrow (by omega : 0 < N) q)} (common N) := by
  have h : 0 < N := by omega
  refine ⟨⟨common_two b,(arrow_iff h (common_pos N)).mpr (dvd_refl _)⟩,?_⟩
  rintro q ⟨r,s⟩
  have a : 0 < q := by omega
  exact Nat.le_of_dvd a ((arrow_iff h a).mp s)

theorem common_one : common 1 = 1 := by
  have e : primes 1 = ∅ := by
    ext p
    rw [mem_primes]
    exact iff_of_false (fun w => (not_lt.mpr w.2) w.1.one_lt) (Finset.notMem_empty _)
  rw [common,e,Finset.prod_empty]

theorem all_one (a : 0 < q) : Function.Bijective (arrow Nat.one_pos q) :=
  (arrow_iff _ a).mpr (by rw [common_one]; exact one_dvd _)

end WilliamsSSE.Paper.Coefficients
end
