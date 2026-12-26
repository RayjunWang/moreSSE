import Mathlib.Data.Int.ModEq
import Mathlib.RingTheory.Int.Basic
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Log
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Tactic.Ring

/-!
# Exact arithmetic for triangular bases

For the coefficient at a selected minor, an inverse modulo a small
prime is raised to the required prime power. One update squares the
error and every update can reduce modulo the final target.
-/
set_option autoImplicit false
namespace WilliamsSSE.Paper.MinorWeights

variable {p a : ℕ} {z v : ℤ}

theorem trial (hp : p.Prime) (h : ¬ (p:ℤ) ∣ z) :
    ∃ u : ℕ, u < p ∧ z * u ≡ 1 [ZMOD (p:ℤ)] := by
  have u : IsCoprime (p:ℤ) z := by
    rw [Int.isCoprime_iff_nat_coprime,Int.natAbs_natCast,hp.coprime_iff_not_dvd]
    exact fun d => h (Int.natCast_dvd.mpr d)
  obtain ⟨x,y,e⟩ := u
  have r : y % p ≡ y [ZMOD (p:ℤ)] := Int.emod_emod y _
  have v : z*y ≡ 1 [ZMOD (p:ℤ)] := by
    rw [Int.modEq_iff_dvd]
    exact ⟨x,by rw [← e]; ring⟩
  have c : (0:ℤ) < p := (show (0:ℤ)<p by exact_mod_cast hp.pos)
  have d := Int.emod_nonneg y c.ne'
  refine ⟨(y%p).toNat,?_,?_⟩
  · exact (Int.toNat_lt d).mpr (Int.emod_lt_of_pos y c)
  · rw [Int.toNat_of_nonneg d]
    exact ((Int.ModEq.refl z).mul r).trans v

def update (z v : ℤ) := v*(2-z*v)

theorem square_error (z v : ℤ) : 1-z*update z v = (1-z*v)^2 := by unfold update; ring

theorem double (h : z*v ≡ 1 [ZMOD (p:ℤ)^a]) :
    z*update z v ≡ 1 [ZMOD (p:ℤ)^(a+a)] := by
  rw [Int.modEq_iff_dvd] at h ⊢
  rw [square_error,pow_add,← pow_two]
  exact pow_dvd_pow_of_dvd h 2

def lift (p a : ℕ) (z v : ℤ) : ℕ → ℤ
  | 0 => v
  | n+1 => update z (lift p a z v n) % (p:ℤ)^a

theorem precision (h : z*v ≡ 1 [ZMOD (p:ℤ)]) (a n : ℕ) :
    z*lift p a z v n ≡ 1 [ZMOD (p:ℤ)^(min (2^n) a)] := by
  induction n with
  | zero =>
    rw [lift,pow_zero]
    exact Int.ModEq.of_dvd (by simpa using
      (pow_dvd_pow (p:ℤ) (show min 1 a ≤ 1 by omega))) h
  | succ n ih =>
    have e : min (2^(n+1)) a ≤ min (2^n) a + min (2^n) a := by rw [pow_succ]; omega
    let u := update z (lift p a z v n)
    have v' : u % (p:ℤ)^a ≡ u [ZMOD (p:ℤ)^a] := Int.emod_emod _ _
    exact (Int.ModEq.of_dvd (pow_dvd_pow _ (min_le_right _ _)) ((Int.ModEq.refl z).mul v')).trans
      (Int.ModEq.of_dvd (pow_dvd_pow _ e) (double ih))

theorem prime_power (hp : p.Prime) (h : ¬ (p:ℤ) ∣ z) (a : ℕ) :
    ∃ u : ℕ, u < p ∧ z*u ≡ 1 [ZMOD (p:ℤ)] ∧
      z*lift p a z u (Nat.clog 2 a) ≡ 1 [ZMOD (p:ℤ)^a] := by
  obtain ⟨u,v,w⟩ := trial hp h
  have e := precision w a (Nat.clog 2 a)
  rw [min_eq_right (Nat.le_pow_clog (by decide) a)] at e
  exact ⟨u,v,w,e⟩

theorem lift_bound (hp : p.Prime) (ha : 0 < a) {u : ℕ} (h : u < p) (z : ℤ) (n : ℕ) :
    0 ≤ lift p a z u n ∧ lift p a z u n < (p:ℤ)^a := by
  cases n with
  | zero =>
    have v := h.trans_le (show p ≤ p^a by simpa using (Nat.pow_le_pow_right hp.pos ha))
    exact ⟨Int.natCast_nonneg _,by rw [lift];exact_mod_cast v⟩
  | succ n =>
    have d := pow_pos ((show (0:ℤ)<p by exact_mod_cast hp.pos)) a
    rw [lift]
    exact ⟨Int.emod_nonneg _ d.ne',Int.emod_lt_of_pos _ d⟩

end WilliamsSSE.Paper.MinorWeights
