import Paper.CoefficientGenerate

/-! # Dropping one copy of each prime in a modulus -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Coefficients
open Williams Williams.Restriction Williams.Restriction.Stable
open Williams.Restriction.Truncation Williams.Layer
variable {R S T G J : Type} [CommRing R] [CommRing S] [CommRing T] [Group G] [Group J]
variable {t η a b : R} {i j k l p : ℕ} {α : ℕ × ℕ} {m : ℤ}
variable {f : R →+* S} {g : St R →* G} {u v z : St R}
open Layers
variable {N M D q d n j r s : ℕ} {h : 0 < N}
variable {i k : ℕ} {x : RingAt N}
open Residues
variable {v w : SG.Vector N}
open scoped Fin.CommRing Fin.NatCast

def dropPrimes (q : ℕ) := q / radical q

theorem reconstruct (q : ℕ) : radical q * dropPrimes q = q :=
  Nat.mul_div_cancel' (radical_dvd q)

theorem drop_dvd (q : ℕ) : dropPrimes q ∣ q := ⟨radical q,(mul_comm ..).trans (reconstruct _ ) |>.symm⟩

theorem prime_mem (g : 0 < q) (pr : p.Prime) (d : p ∣ q) : p ∈ q.primeFactors :=
  Nat.mem_primeFactors.mpr ⟨pr,d,g.ne'⟩

theorem prime_rad (g : 0 < q) (pr : p.Prime) (d : p ∣ q) : p ∣ radical q :=
  Finset.dvd_prod_of_mem id (prime_mem g pr d)

theorem prime_drop (g : 0 < q) (pr : p.Prime) :
    p^(k+1) ∣ q ↔ p ∣ q ∧ p^k ∣ dropPrimes q := by
  constructor
  · intro f
    have d := (dvd_pow_self p (Nat.succ_ne_zero k)).trans f
    refine ⟨d,?_⟩
    let L := q.primeFactors.erase p
    have e : p.Coprime (∏ l ∈ L, l) := by
      apply Nat.Coprime.prod_right
      intro l a
      obtain ⟨ne,u⟩ := Finset.mem_erase.mp a
      exact (Nat.coprime_primes pr (Nat.mem_primeFactors.mp u).1).mpr ne.symm
    have u : p * (∏ l ∈ L, l) = radical q :=
      Finset.mul_prod_erase _ id (prime_mem g pr d)
    have r : q=p*((∏ l ∈ L, l)*dropPrimes q) := by rw [← mul_assoc,u,reconstruct]
    rw [pow_succ',r] at f
    exact (e.pow_left k).dvd_of_dvd_mul_left (Nat.dvd_of_mul_dvd_mul_left pr.pos f)
  rintro ⟨d,v⟩
  rw [pow_succ']
  exact (Nat.mul_dvd_mul (prime_rad g pr d) v).trans (dvd_of_eq (reconstruct q))

theorem raise_prime (g : 0 < q) (pr : p.Prime) (v : 0 < k)
    (e : p^k ∣ dropPrimes q) : p^(k+1) ∣ q :=
  (prime_drop g pr).mpr ⟨((dvd_pow_self p v.ne').trans e).trans (drop_dvd _),e⟩

theorem finite_radical (g : 0 < q) : q ∣ radical q ^ q := by
  rw [Nat.dvd_iff_prime_pow_dvd_dvd]
  intro p k pr e
  by_cases t : k=0
  · simp [t]
  have u : p ∣ q := (dvd_pow_self p t).trans e
  have a : k ≤ q := (Nat.lt_pow_self pr.one_lt (n:=k)).le.trans (Nat.le_of_dvd g e)
  exact (pow_dvd_pow_of_dvd (prime_rad g pr u) k).trans (pow_dvd_pow _ a)

end WilliamsSSE.Paper.Coefficients
end
