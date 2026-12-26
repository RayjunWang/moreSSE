import Paper.Newton

/-!
# Combining the selected minors prime by prime

The term for p has residue one on the p-primary part and zero on
the other parts. This also covers the empty prime set when m₀ = 1.
-/
set_option autoImplicit false
namespace WilliamsSSE.Paper.MinorWeights
open Finset

def part (m p : ℕ) := p^m.factorization p
def other (m p : ℕ) := m / part m p

variable {p q m : ℕ}

theorem off (hm : m ≠ 0) (hp : p.Prime) (h : p ≠ q) : part m p ∣ other m q := by
  apply (hp.pow_dvd_iff_le_factorization (Nat.ordCompl_pos q hm).ne').mpr
  rw [Nat.factorization_ordCompl,Finsupp.erase_ne h]

theorem together (hm : m ≠ 0) {z : ℤ}
    (h : ∀ p ∈ m.primeFactors, (part m p : ℤ) ∣ z) : (m:ℤ) ∣ z := by
  rw [Int.natCast_dvd,Nat.dvd_iff_prime_pow_dvd_dvd]
  intro p k hp e
  by_cases hk : k=0
  · simp [hk]
  have vp : p ∣ m := (dvd_pow_self p hk).trans e
  have u := (hp.pow_dvd_iff_le_factorization hm).mp e
  exact (pow_dvd_pow p u).trans
    (Int.natCast_dvd.mp (h p (Nat.mem_primeFactors.mpr ⟨hp,vp,hm⟩)))

def coefficient (m : ℕ) (v : ℕ → ℤ) (p : ℕ) : ℤ := other m p * v p

def total (m : ℕ) (v z : ℕ → ℤ) := ∑ p ∈ m.primeFactors, coefficient m v p * z p

def Right (m : ℕ) (v z : ℕ → ℤ) := ∀ p ∈ m.primeFactors,
  ((other m p:ℤ)*z p)*v p ≡ 1 [ZMOD (part m p:ℤ)]

theorem correct {v z : ℕ → ℤ} (hm : m ≠ 0) (a : Right m v z) :
    (m:ℤ) ∣ 1-total m v z := by
  apply together hm
  intro p hp
  have q := (Nat.mem_primeFactors.mp hp).1
  have u := Int.modEq_iff_dvd.mp (a p hp)
  rw [show ((other m p:ℤ)*z p)*v p = coefficient m v p * z p from mul_right_comm ..] at u
  have e : (part m p : ℤ) ∣ ∑ i ∈ m.primeFactors.erase p, coefficient m v i * z i := by
    apply dvd_sum
    intro i hi
    have g : (part m p : ℤ) ∣ (other m i:ℤ) :=
      Int.natCast_dvd_natCast.mpr (off hm q (mem_erase.mp hi).1.symm)
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left g _) _
  rw [total,← add_sum_erase _ _ hp,← sub_sub]
  exact dvd_sub u e

theorem combination {v z : ℕ → ℤ} (hm : m ≠ 0) (a : Right m v z) :
    total m v z + (1-total m v z) / m * m = 1 := by
  rw [Int.ediv_mul_cancel (correct hm a)]
  ring

def initial (m : ℕ) (z : ℕ → ℤ) (p : ℕ) : ℕ :=
  ((List.range p).find? fun (u : ℕ) => decide ((((other m p:ℤ)*z p)*u) % p = 1 % (p:ℤ))).getD 0

def lifted (m : ℕ) (z : ℕ → ℤ) (p : ℕ) : ℤ :=
  lift p (m.factorization p) (other m p * z p) (initial m z p) (Nat.clog 2 (m.factorization p))

theorem initial_ok (hm : m ≠ 0) {z : ℕ → ℤ} (hp : p.Prime) (hz : ¬(p:ℤ) ∣ z p) :
    initial m z p < p ∧ ((other m p:ℤ)*z p)*initial m z p ≡ 1 [ZMOD (p:ℤ)] := by
  have h : ¬(p:ℤ) ∣ (other m p:ℤ)*z p := by
    intro w
    rcases Int.Prime.dvd_mul hp w with t|t
    · rw [Int.natAbs_natCast] at t
      exact Nat.not_dvd_ordCompl hp hm t
    · exact hz (Int.natCast_dvd.mpr t)
  obtain ⟨u,v,e⟩ := trial hp h
  let f (i : ℕ) := decide ((((other m p:ℤ)*z p)*i) % p = 1 % (p:ℤ))
  have t : f u = true := decide_eq_true e
  have w : (List.range p).find? f ≠ none := by
    intro he
    have c := List.find?_eq_none.mp he u (List.mem_range.mpr v)
    simp [t] at c
  obtain ⟨i,hf⟩ := Option.ne_none_iff_exists'.mp w
  have s : initial m z p = i := by
    change ((List.range p).find? f).getD 0 = i
    rw [hf]; rfl
  rw [s]
  exact ⟨List.mem_range.mp (List.mem_of_find?_eq_some hf), of_decide_eq_true
    (show f i = true from List.find?_some hf)⟩

theorem right {z : ℕ → ℤ} (hm : m ≠ 0)
    (h : ∀ p ∈ m.primeFactors, ¬ (p:ℤ) ∣ z p) : Right m (lifted m z) z := by
  intro p hp
  have a := (initial_ok hm (Nat.mem_primeFactors.mp hp).1 (h p hp)).2
  have q := precision a (m.factorization p) (Nat.clog 2 (m.factorization p))
  rw [min_eq_right (Nat.le_pow_clog (by decide) _)] at q
  rw [part,Nat.cast_pow]
  exact q

end WilliamsSSE.Paper.MinorWeights
