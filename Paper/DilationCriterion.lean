import Paper.DilationFour

/-! # Exact annihilator criterion in the stable Steinberg group -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Dilation
open Williams Williams.StationaryTriangles Matrix Patterns Signed Orders Periods
open scoped Fin.CommRing Fin.NatCast
variable {m n d N k j c : ℕ} [NeZero m] [NeZero d]
open Bridge Williams.PositiveDelay Polynomial
open Decoration Orbits
variable {q p r i : ℕ} [NeZero q]
variable {G : Type} [AddCommGroup G] {hn : 0 < N}

open Layers (encode encode_zero encode_add encode_bijective)
theorem disjoint (x : G) (h : x ∈ away p G) (u : (p^k) • x = 0) : x = 0 := by
  obtain ⟨b,w,e⟩ := h
  apply AddMonoid.addOrderOf_eq_one_iff.mp
  apply Nat.eq_one_of_dvd_one
  have t := Nat.dvd_gcd (addOrderOf_dvd_iff_nsmul_eq_zero.mpr u)
    (addOrderOf_dvd_iff_nsmul_eq_zero.mpr e)
  exact t.trans (w.pow_left k).gcd_eq_one.dvd

theorem total_zero (v : SG.Vector N) : N.factorial • v = 0 := by
  rw [decompose v,Finset.smul_sum]
  apply Finset.sum_eq_zero
  intro i _
  rw [smul_comm]
  obtain ⟨a,h⟩ := Nat.dvd_factorial (Nat.succ_pos i.val) i.isLt
  rw [h,mul_comm,mul_smul,killed,smul_zero,smul_zero]

theorem encode_nat (hn : 0 < N) (n : ℕ) (v : SG.Vector N) :
    encode hn (n • v) = (encode hn v)^n := by
  induction n with
  | zero => rw [zero_smul,encode_zero,pow_zero]
  | succ n ih => rw [succ_nsmul,encode_add,ih,pow_succ]

def Annihilates (hn : 0 < N) (p c : ℕ) :=
  ∀ x : Layers.relativeGroup N hn, ∀ k : ℕ, x^(p^k) = 1 → sigma hn c x = 1

theorem criterion (pp : Nat.Prime p) :
    Annihilates hn p c ↔ PrimaryZero hn p c := by
  have e (v : SG.Vector N) : encode hn (action hn c v) = sigma hn c (encode hn v) :=
    Subtype.ext (action_spec hn c v)
  constructor
  · intro h v
    refine ⟨ordCompl[p] N.factorial,Nat.coprime_ordCompl pp (Nat.factorial_pos _).ne',?_⟩
    apply (encode_bijective hn).1
    rw [← map_nsmul,e,encode_zero]
    apply h _ (N.factorial.factorization p)
    rw [← encode_nat,← mul_smul,Nat.ordProj_mul_ordCompl_eq_self,total_zero,encode_zero]
  intro h x k t
  obtain ⟨v,rfl⟩ := (encode_bijective hn).2 x
  have z : (p^k) • v = 0 :=
    (encode_bijective hn).1 (by rw [encode_nat,t,encode_zero])
  rw [← e,disjoint _ (h v) (k:=k) (by rw [← map_nsmul,z,map_zero]),encode_zero]

def weight (p N : ℕ) := if p = 2 ∧ 4 ≤ N then 2 else 1

theorem sharp (hn : 0 < N) (pp : Nat.Prime p) (b : p ≤ N) (c : ℕ) :
    Annihilates hn p c ↔ p^(weight p N) ∣ c := by
  rw [criterion pp]
  by_cases a : p = 2
  · subst p
    by_cases h : 4 ≤ N
    · rw [weight,if_pos ⟨rfl,h⟩]
      exact ⟨necessary_four h,even⟩
    rw [weight,if_neg (by simp [h]),pow_one]
    exact ⟨necessary pp b,no_exchange (by omega)⟩
  rw [weight,if_neg (by simp [a]),pow_one]
  exact ⟨necessary pp b,odd pp a⟩

end WilliamsSSE.Paper.Dilation
end
