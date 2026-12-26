import Paper.Remainders
import Mathlib.Algebra.GCDMonoid.Finset

/-!
# Capped valuations and witnesses

The distinguished positive entry A is a power of a small determinant.
Zero minors have the maximal capped valuation. Only one minimizing
minor per prime divisor of A is needed.
-/
set_option autoImplicit false
namespace WilliamsSSE.Paper.MinorWeights
open Finset
variable {X : Type} [Fintype X] {f : X → ℤ} {A p : ℕ}

def divisor (f : X → ℤ) := univ.gcd (fun x => (f x).natAbs)

theorem divides (f : X → ℤ) (x : X) : (divisor f : ℤ) ∣ f x :=
  Int.natCast_dvd.mpr (gcd_dvd (f:=fun i => (f i).natAbs) (mem_univ x))

structure Distinguished (f : X → ℤ) (A : ℕ) (a : X) : Prop where
  nz : A ≠ 0
  value : f a = A

variable {a : X}

theorem Distinguished.dvd (d : Distinguished f A a) : divisor f ∣ A := by
  have h := divides f a
  rwa [d.value,Int.natCast_dvd_natCast] at h

theorem Distinguished.pos (d : Distinguished f A a) : divisor f ≠ 0 := by
  intro e
  have h := d.dvd
  rw [e,zero_dvd_iff] at h
  exact d.nz h

def capped (p A : ℕ) (x : ℤ) : ℕ :=
  if x=0 then A.factorization p else min (A.factorization p) (x.natAbs.factorization p)

theorem le_capped (hp : p.Prime) (ha : A ≠ 0) (x : ℤ) (k : ℕ) :
    k ≤ capped p A x ↔ p^k ∣ A ∧ p^k ∣ x.natAbs := by
  rw [capped,hp.pow_dvd_iff_le_factorization ha]
  by_cases e : x=0
  · simp [e]
  · rw [if_neg e,le_min_iff,hp.pow_dvd_iff_le_factorization (Int.natAbs_ne_zero.mpr e)]

variable [Nonempty X]

def exponent (f : X → ℤ) (A p : ℕ) := univ.inf' univ_nonempty (fun x => capped p A (f x))

theorem exponent_eq (d : Distinguished f A a) (hp : p.Prime) :
    exponent f A p = (divisor f).factorization p := by
  apply le_antisymm
  · rw [← hp.pow_dvd_iff_le_factorization d.pos]
    apply Finset.dvd_gcd
    intro x hx
    exact ((le_capped hp d.nz (f x) _).mp (inf'_le _ hx)).2
  · apply le_inf'
    intro x _
    apply (le_capped hp d.nz _ _).mpr
    have h := Nat.ordProj_dvd (divisor f) p
    exact ⟨h.trans d.dvd,h.trans (Int.natCast_dvd.mp (divides f x))⟩

theorem product (d : Distinguished f A a) :
    ∏ p ∈ A.primeFactors, p^exponent f A p = divisor f := by
  calc
    _ = ∏ p ∈ A.primeFactors, p^(divisor f).factorization p := by
      apply prod_congr rfl
      intro p hp
      rw [exponent_eq d (Nat.mem_primeFactors.mp hp).1]
    _ = ∏ p ∈ (divisor f).primeFactors, p^(divisor f).factorization p := by
      symm
      apply prod_subset (Nat.primeFactors_mono d.dvd d.nz)
      intro p hp w
      have h : ¬p ∣ divisor f := fun v => w (Nat.mem_primeFactors.mpr
        ⟨(Nat.mem_primeFactors.mp hp).1,v,d.pos⟩)
      rw [Nat.factorization_eq_zero_of_not_dvd h,pow_zero]
    _ = _ := (Nat.prod_primeFactors_pow_factorization d.pos).symm

theorem selected (d : Distinguished f A a) (hp : p ∈ (A/divisor f).primeFactors)
    {i : X} (hi : exponent f A p = capped p A (f i)) :
    ¬ (p:ℤ) ∣ f i / divisor f := by
  obtain ⟨q,v,_⟩ := Nat.mem_primeFactors.mp hp
  intro w
  have u : divisor f*p ∣ A := (Nat.dvd_div_iff_mul_dvd d.dvd).mp v
  have z : divisor f*p ∣ (f i).natAbs := by
    rw [← Int.natCast_dvd,Nat.cast_mul]
    exact (Int.dvd_ediv_iff_mul_dvd (divides f i)).mp w
  have k : p^((divisor f).factorization p+1) ∣ divisor f*p := by
    rw [pow_succ]
    exact mul_dvd_mul (Nat.ordProj_dvd ..) (dvd_refl _)
  rw [exponent_eq d q] at hi
  have c := (le_capped q d.nz (f i) _).mpr ⟨k.trans u,k.trans z⟩
  rw [← hi] at c
  omega

theorem exists_selection (f : X → ℤ) (A : ℕ) :
    ∃ select : ℕ → X, ∀ p, exponent f A p = capped p A (f (select p)) := by
  choose x _ v using fun p => exists_mem_eq_inf' (univ_nonempty : (univ : Finset X).Nonempty)
    (fun i => capped p A (f i))
  exact ⟨x,v⟩

end WilliamsSSE.Paper.MinorWeights
