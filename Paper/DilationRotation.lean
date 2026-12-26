import Paper.DilationCounts

/-! # Vanishing of the primary part of the total rotation -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Dilation
open Williams Williams.StationaryTriangles Matrix Patterns Signed Orders Periods
open scoped Fin.CommRing Fin.NatCast
variable {m n d N k j c : ℕ} [NeZero m] [NeZero d]
open Bridge Williams.PositiveDelay Polynomial
open Decoration Orbits
variable {q p r i : ℕ} [NeZero q]

theorem divisible (pp : Nat.Prime p) (pc : p ∣ c) (h : ordProj[p] d ∣ m) :
    ordProj[p] d ∣ Fintype.card (Reps c m d) := by
  let a := ordProj[p] d
  let b := ordCompl[p] d
  have w : a*b = d := Nat.ordProj_mul_ordCompl_eq_self d p
  have t : 0 < a := pow_pos pp.pos _
  have v : d.factorization p ≤ m := by
    have e := Nat.lt_pow_self pp.one_lt (n := d.factorization p)
    exact e.le.trans (Nat.le_of_dvd (NeZero.pos _) h)
  have l : a ∣ c^m :=
    (pow_dvd_pow_of_dvd pc (d.factorization p)).trans (pow_dvd_pow c v)
  have s := (Nat.mul_dvd_mul h l).trans (count_divides c m d (NeZero.pos _))
  rw [Streams.exact_count,count_orbits] at s
  have u : a ∣ b * Fintype.card (Reps c m d) := by
    apply Nat.dvd_of_mul_dvd_mul_left t
    rw [← mul_assoc,w,mul_comm d]
    exact s
  exact ((Nat.coprime_ordCompl pp (NeZero.ne d)).pow_left (d.factorization p)).dvd_of_dvd_mul_left u

theorem rotation (pp : Nat.Prime p) (pc : p ∣ c) (m d : ℕ) [NeZero m] [NeZero d] :
    ordProj[p] d ∣ (move c m d).index.val := by
  let q := ordProj[p] d
  let _ : NeZero q := ⟨(pow_pos pp.pos _).ne'⟩
  have a : q ∣ d := Nat.ordProj_dvd d p
  apply (red_zero a _).mp
  by_cases b : q ∣ m
  · rw [phase_index a b,Fin.natCast_eq_zero]
    exact divisible pp pc b
  exact colour_index pp rfl a b c

end WilliamsSSE.Paper.Dilation
end
