import Paper.PeriodRadius
import Paper.PrimitiveCut

/-!
# Removing closed paths of smaller least period
-/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.PeriodEstimate
open Matrix Polynomial
variable {I : Type} [Fintype I] [DecidableEq I]
  {M T P : Matrix I I ℂ} {z : ℂ} {x y : I → ℂ} {k n : ℕ}

open Filter Topology
variable {r : ℝ}

open Stationary Perron Signed Periods Streams Growth
variable {m d : ℕ} {A : Mat m m} {v w : Fin m → ℝ}
open Finset

def orbitCount (A : Mat m m) (d : ℕ) [NeZero d] := Fintype.card (wheel d A).Base

def excess (A : Mat m m) (d : ℕ) :=
  ∑ j ∈ d.properDivisors, (exacts A j).card

theorem orbit_identity (A : Mat m m) (d : ℕ) [NeZero d] :
    trace (A^d) = d * orbitCount A d + excess A d := by
  have e := trace_eq_sum A d
  rw [← Nat.insert_self_properDivisors (NeZero.ne d),
    sum_insert Nat.self_notMem_properDivisors,exact_count,count_orbits,mul_comm] at e
  exact e

theorem divisor_subset (hd : 0 < d) : d.properDivisors ⊆ range (d/2 + 1) := by
  intro j hj
  have g := Growth.short hd hj
  rw [mem_range]
  omega

theorem divisor_card (hd : 0 < d) : d.properDivisors.card ≤ d/2 := by
  have h : d.properDivisors ⊆ Icc 1 (d/2) := by
    intro j hj
    have g := Growth.short hd hj
    have e := Nat.pos_of_mem_properDivisors hj
    exact mem_Icc.mpr (by omega)
  simpa only [Nat.card_Icc,Nat.add_sub_cancel] using card_le_card h

theorem excess_cap (h : PerronPair A r v w) (hd : 0 < d) :
    (excess A d : ℝ) ≤ m * ∑ j ∈ range (d/2+1), r^j := by
  have hr := h.rate
  rw [excess,Nat.cast_sum,mul_sum]
  refine le_trans (sum_le_sum (s:=d.properDivisors) (f:=fun j => ((exacts A j).card : ℝ))
    (g:=fun j => (m : ℝ) * r^j) ?_) (sum_le_sum_of_subset_of_nonneg (divisor_subset hd)
      (fun _ _ _ => by positivity))
  intro j hj
  have p := Nat.pos_of_mem_properDivisors hj
  exact le_trans (Nat.cast_le.mpr (small_count A j p)) (trace_cap h p)

end WilliamsSSE.Paper.PeriodEstimate
end
