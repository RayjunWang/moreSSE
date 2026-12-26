import Paper.SharpRule
import Mathlib.RingTheory.Binomial
import Mathlib.Algebra.Ring.Periodic

/-! # Generalized binomial coefficients for arbitrary signed labels -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Sharp
open Williams.PositiveDelay WilliamsSSE.Signed WilliamsSSE.Orders WilliamsSSE.Periods
open WilliamsSSE.Patterns WilliamsSSE.Orbits Matrix Finset
open scoped Fin.CommRing Fin.NatCast Classical
variable {m n d : ℕ} {P : Mat m n} {Q : Mat n m}
open WilliamsSSE.LocalTest WilliamsSSE.Differences Williams.StationaryTriangles
open LowPeriods
variable {j L h k : ℕ}

theorem choose_periodic (a : Sufficient j L) (b : k ≤ j) :
    Function.Periodic (fun x : ℤ => ((Ring.choose x k : ℤ) : ZMod j)) (L : ℤ) := by
  intro x
  dsimp
  rw [add_comm,Ring.add_choose_eq _ (Commute.all _ _),
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,Int.cast_sum]
  rw [sum_eq_single_of_mem 0 (mem_range.mpr (by omega))]
  · simp
  intro i hi ne
  have h := a i (by omega) ((Nat.le_of_lt_succ (mem_range.mp hi)).trans b)
  rw [Int.cast_mul,Ring.choose_natCast,Int.cast_natCast,
    (ZMod.natCast_eq_zero_iff _ _).mpr h,zero_mul]

theorem choose_signed (a : Sufficient j L) (b : k ≤ j) {x y : ℤ} (e : x ≡ y [ZMOD L]) :
    ((Ring.choose x k : ℤ) : ZMod j) = ((Ring.choose y k : ℤ) : ZMod j) := by
  obtain ⟨t,h⟩ := Int.modEq_iff_dvd.mp e
  have u := (choose_periodic a b).int_mul t x
  rw [Int.cast_id,show x + t * L = y by rw [mul_comm t,← h]; ring] at u
  exact u.symm

theorem choose_scale (a : Sufficient (j+1) L) (b : k ≤ j+1)
    {x y : ℤ} (e : x ≡ y [ZMOD L]) (v : Fin (j+1)) :
    Ring.choose x k • v = Ring.choose y k • v := by
  rw [zsmul_eq_mul,zsmul_eq_mul]
  have u : ((Ring.choose x k : ℤ) : Fin (j+1)) = ((Ring.choose y k : ℤ) : Fin (j+1)) :=
    choose_signed a b e
  rw [u]

theorem truncate (f : ℕ → Fin (j+1)) (b : Small (j+2) f) (n : ℕ) :
    (∑ k ∈ range (j+2), Ring.choose (n:ℤ) k • (delta^[k] f) 0) = f n := by
  have t := shift_sum f 0 n
  rw [zero_add] at t
  rw [t]
  simp only [Ring.choose_natCast,natCast_zsmul]
  have out (k : ℕ) (h : j+2 ≤ k) :
      n.choose k • (delta^[k] f) 0 = 0 := by
    rw [beyond_degree b h,Pi.zero_apply,smul_zero]
  rcases le_total (j+2) (n+1) with h|h
  · exact sum_subset (range_mono h) fun i _ m => out i (le_of_not_gt (mt mem_range.mpr m))
  symm
  apply sum_subset (range_mono h)
  intro i _ m
  have le : n < i := le_of_not_gt (mt mem_range.mpr m)
  rw [Nat.choose_eq_zero_of_lt le,zero_smul]

end WilliamsSSE.Paper.Sharp
end
