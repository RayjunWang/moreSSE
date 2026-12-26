import Paper.ResidueExact
import Mathlib.Data.Nat.GCD.BigOperators

/-! # One modulus for the full vector -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Residues
open Williams Williams.Restriction Williams.Restriction.Stable Williams.Restriction.Truncation
open Williams.Layer Symbols Layers Matrix Finset
open scoped Fin.CommRing Fin.NatCast
variable {N d m n j p q k s r : ℕ} {R : Type} [CommRing R]
    {x y z t a b : RingAt N} {h : 0 < N}

def primes (m : ℕ) := (range (m+1)).filter Nat.Prime

def common (m : ℕ) := ∏ p ∈ primes m, p^(Nat.log p m+1)

theorem mem_primes : p ∈ primes m ↔ p.Prime ∧ p ≤ m := by
  simp [primes,and_comm]

theorem all_bound (u : 0 < d) (v : d ≤ m) : bound d ∣ common m := by
  have e : d.primeFactors ⊆ primes m := by
    intro p g
    obtain ⟨pp,b,_⟩ := Nat.mem_primeFactors.mp g
    exact mem_primes.mpr ⟨pp,(Nat.le_of_dvd u b).trans v⟩
  have h : d ∣ ∏ p ∈ primes m, p^Nat.log p m := by
    rw [Nat.dvd_iff_prime_pow_dvd_dvd]
    intro p k pp q
    by_cases z : k=0
    · simp [z]
    have a := Nat.le_log_of_pow_le pp.one_lt ((Nat.le_of_dvd u q).trans v)
    exact (pow_dvd_pow p a).trans
      (dvd_prod_of_mem (fun q => q^Nat.log q m)
        (e (Nat.mem_primeFactors.mpr ⟨pp,(dvd_pow_self p z).trans q,u.ne'⟩)))
  unfold common
  simp only [pow_succ,Finset.prod_mul_distrib]
  exact Nat.mul_dvd_mul h (Finset.prod_dvd_prod_of_subset _ _ _ e)

theorem prime_product {S : Finset ℕ} {f : ℕ → ℕ}
    (t : ∀ p ∈ S, p.Prime) (v : ∀ p ∈ S, p^f p ∣ q) : (∏ p ∈ S, p^f p) ∣ q := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert p S n ih =>
    have c : (p^f p).Coprime (∏ x ∈ S, x^f x) := by
      apply Nat.Coprime.prod_right
      intro x g
      have w := (Nat.coprime_primes (t p (mem_insert_self ..)) (t x (mem_insert_of_mem g))).mpr
        (show p ≠ x by rintro rfl;exact n g)
      exact (w.pow_left _).pow_right _
    rw [prod_insert n]
    exact c.mul_dvd_of_dvd_of_dvd (v _ (mem_insert_self ..))
      (ih (fun i e => t i (mem_insert_of_mem e)) (fun i e => v i (mem_insert_of_mem e)))

theorem common_iff (h : 0 < N) : (∀ i : Fin N, Uniform h i q) ↔ common N ∣ q := by
  refine ⟨fun v => ?_,fun f i => uniform _ _ ((all_bound (Nat.succ_pos i.val) i.isLt).trans f)⟩
  apply prime_product (fun p t => (mem_primes.mp t).1)
  intro p t
  obtain ⟨pp,u⟩ := mem_primes.mp t
  have a := Nat.log_pos pp.one_lt u
  have b := Nat.pow_log_le_self p h.ne'
  have r : 1 < p^Nat.log p N := one_lt_pow₀ pp.one_lt a.ne'
  have z := (exact_modulus (i:=⟨p^Nat.log p N - 1,by omega⟩) h (by dsimp;omega)).mp (v _)
  change bound (p^Nat.log p N-1+1) ∣ q at z
  rw [Nat.sub_add_cancel r.le] at z
  exact (extra pp (dvd_refl _) a (by omega)).trans z

end WilliamsSSE.Paper.Residues
end
