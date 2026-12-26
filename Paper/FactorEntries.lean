import Paper.FactorMarks

/-! # Support and signs for the nonnegative return blocks -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Factorial
open Williams WilliamsSSE.Bridge Polynomial
open Williams.Restriction Williams.Restriction.Stable Williams.Restriction.Truncation
open Williams.Layer Symbols
variable {N n j m k : ℕ} {u v z : Z} {R : Type} [CommRing R]
variable (a : SG.Vector N)
open Williams.PositiveDelay
variable {i d h : ℕ}

open Matrix Williams.StationaryTriangles
variable {M : Type} [AddCommGroup M] [Module Z M]

def returns (n : ℕ) : Matrix Slot Slot ℕ :=
  Matrix.of fun i j => (-(diagram a i j).coeff (n+1)).toNat

theorem start_based (N : ℕ) : Elementary.layer (startPoly N) 0 = 1 := by
  ext i j
  rw [Elementary.layer,of_apply,startPoly,Matrix.sub_apply,coeff_sub,flat,of_apply,
    seed,Renewal.series_constant,sub_zero,one_apply,one_apply]
  split <;> simp

theorem diag_based : Elementary.layer (diagram a) 0 = 1 := by
  rw [← relation]
  exact initial_mul (initial (Nat.succ_pos _) (triple_low a)) (start_based N)

theorem neg_coeff (i j : Slot) (n : ℕ) :
    -(diagram a i j).coeff (n+1) =
      (if n < span N+1 then (chunk N (n+1):ℤ) else 0)+((1-triple a) i j).coeff (n+1) := by
  rw [diagram,Matrix.sub_apply,coeff_sub,flat,of_apply,seed,Renewal.series_coeff,
    Matrix.sub_apply,coeff_sub,one_apply]
  by_cases hij : i = j <;> simp [hij,coeff_one] <;> ring

theorem low (i j : Slot) (h : n < N+1) : ((1-triple a) i j).coeff n = 0 := by
  have t : (reduce (N+1)).mapMatrix (1-triple a) = 0 := by
    rw [map_sub,map_one,triple_low,sub_self]
  exact X_pow_dvd_iff.mp (Phase.divisible (show reduce (N+1) ((1-triple a) i j) = 0 from
    congrFun (congrFun t i) j)) _ h

theorem outside (hn : 0 < N) (i j : Slot) (h : n < N ∨ span N < n) :
    -(diagram a i j).coeff (n+1) = 0 := by
  rw [neg_coeff]
  rcases h with h|h
  · rw [low a i j (by omega)]
    simp [chunk,show ¬ N < n+1 by omega]
  rw [if_neg (by omega),coeff_eq_zero_of_natDegree_lt
    ((difference_size a hn i j).1.trans_lt (by rw [← order hn];omega)),zero_add]

theorem inside (hn : 0 < N) (i j : Slot) (l : N ≤ n) (h : n ≤ span N) :
    0 < -(diagram a i j).coeff (n+1) := by
  rw [neg_coeff,if_pos (by omega)]
  have e : (2:ℤ)^bits N+1 ≤ chunk N (n+1) := by
    have b := chunk_large hn (Nat.lt_succ_of_le l)
    unfold limit at b
    exact_mod_cast b
  have u := (abs_le.mp ((difference_size a hn i j).2.coeff (n+1))).1
  omega

theorem returns_coeff (hn : 0 < N) (i j : Slot) (n : ℕ) :
    (returns a n i j : ℤ) = -(diagram a i j).coeff (n+1) := by
  apply Int.toNat_of_nonneg
  by_cases h : n < N ∨ span N < n
  · exact (outside a hn i j h).ge
  exact (inside a hn i j (by omega) (by omega)).le

theorem reads (hn : 0 < N) : Phase.Rail.Reads (returns a) (diagram a) := by
  intro n
  exact Matrix.ext fun i j => returns_coeff a hn i j n

theorem fits (hn : 0 < N) : Delay.Fits (span N+1) (diagram a) := by
  refine ⟨diag_based a,?_⟩
  intro n h
  cases n with
  | zero => omega
  | succ n => exact Matrix.ext fun i j => neg_eq_zero.mp (outside a hn i j (n:=n) (.inr (by omega)))

end WilliamsSSE.Paper.Factorial
end
