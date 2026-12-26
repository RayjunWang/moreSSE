import Paper.SpectralZero
import Paper.Binary

/-! # Sharpness on scalar shifts at prime periods -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Spectral
open Williams WilliamsSSE.Bridge Polynomial Matrix Finset
open Williams.Restriction Williams.Restriction.Stable Williams.Congruence
open Williams.Congruence.Slots Williams.Restriction.Truncation
open Williams.Layer Layers _root_.WilliamsSSE.Paper.Dilation Dilation.Scalar
open Williams.PositiveDelay WilliamsSSE.Periods WilliamsSSE.Orbits
open WilliamsSSE.Signed (Mat)
open Decoration
open scoped Fin.CommRing Fin.NatCast
variable {p n m N i : ℕ}

def scalar (p : ℕ) : Mat 1 1 := fun _ _ => p

theorem scalar_det (p : ℕ) :
    (1-(X:Z) • cm (ints (scalar p))).det = 1-X * C (p:ℤ) := by
  rw [Matrix.det_fin_one]
  simp [cm,ints,scalar]

theorem weaker (p w : ℕ) (i : ℕ) (hi : 0 < i) :
    (p:ℤ)^(w*i) ∣ (1-(X:Z) • cm (ints (scalar (p^w)))).det.coeff i := by
  obtain _|i := i
  · omega
  rw [scalar_det,coeff_sub,coeff_one,if_neg (Nat.ne_of_gt hi),zero_sub,
    coeff_X_mul,coeff_C,Nat.cast_pow]
  split
  · subst i
    rw [zero_add,mul_one]
    simp
  simp

theorem scalar_trace (p k : ℕ) : trace ((scalar p)^k) = p^k := by
  have h : ((scalar p)^k) 0 0 = p^k := by
    induction k with
    | zero => simp
    | succ k ih => simp [pow_succ,Matrix.mul_apply,ih,scalar]
  simpa [Matrix.trace] using h

theorem fixed (p : ℕ) : Fintype.card (wheel 1 (scalar p)).Base = p := by
  have e := Streams.trace_eq_sum (scalar p) 1
  rw [scalar_trace,pow_one,Nat.divisors_one,Finset.sum_singleton,Streams.exact_count,
    count_orbits,mul_one] at e
  exact e.symm

theorem prime_count (pp : Nat.Prime (p+1)) :
    1 + Fintype.card (wheel (p+1) (scalar (p+1))).Base = (p+1)^p := by
  have h := Streams.trace_eq_sum (scalar (p+1)) (p+1)
  rw [scalar_trace,pow_succ,pp.divisors,Finset.sum_pair pp.one_lt.ne,Streams.exact_count,
    Streams.exact_count,count_orbits,count_orbits,fixed,mul_one] at h
  apply Nat.eq_of_mul_eq_mul_right pp.pos
  rw [add_mul,one_mul,← h]

end WilliamsSSE.Paper.Spectral
end
