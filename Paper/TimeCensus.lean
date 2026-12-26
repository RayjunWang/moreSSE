import Paper.TimeEndpoint
import Paper.CountSpan

/-! # A polynomial-time table of least period counts -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Fast
open Polynomial
open Machine (Small)
open Machine.Bit
variable {X Y Z : Type} {n f g a b : X → ℕ}
variable {Γ : View X} {Δ : View Y} {Θ : View Z}
open Williams.PositiveDelay Matrix Finset WilliamsSSE.Periods
open WilliamsSSE.Signed (Mat)
open Machine (census_trace)
variable {m k l : X → ℕ} {E : ∀ x, Mat (m x) (m x)} {i : ∀ x, Fin (k x)}

theorem Entries.tracePower (p : Entries Γ fun x => ints (E x))
    (a : Brief Γ m) (d : Brief Γ k) :
    Can Γ fun x => (E x ^ k x).trace := by
  have q := p.natPower d a
  simp only [Matrix.trace,diag_apply]
  apply a.sumFin
  intro Y Δ v i s
  exact (q v s s).pos.congr fun _ => by simp

def countsAt {M : ℕ} (E : Mat M M) (K l : ℕ) (i : Fin K) : ℤ :=
  if i.val < l then (count (i.val+1) E:ℤ) else 0

theorem counts_le {M K : ℕ} (E : Mat M M) (l : ℕ) (i : Fin K) :
    (countsAt E K l i).natAbs ≤ ∑ j ∈ range K, (E ^ (j+1)).trace := by
  rw [countsAt]
  split
  · rw [Int.natAbs_natCast]
    have h : count (i.val+1) E ≤ (E ^ (i.val+1)).trace := by
      rw [census_trace];exact Nat.le_add_left _ _
    exact h.trans (single_le_sum (f:=fun j => (E^(j+1)).trace)
      (fun _ _ => Nat.zero_le _) (mem_range.mpr i.isLt))
  · simp

def prior {K : ℕ} (c : Fin K → ℤ) (i : Fin K) :=
  ∑ j : Fin K, if j < i ∧ j.val+1 ∣ i.val+1 then (c j).toNat else 0

theorem prior_eq {M K : ℕ} (E : Mat M M) {l : ℕ} (i : Fin K) (u : i.val ≤ l) :
    prior (countsAt E K l) i =
      ∑ j ∈ range i.val, if j+1 ∣ i.val+1 then count (j+1) E else 0 := by
  unfold prior
  rw [sum_fin_eq_sum_range]
  refine (sum_subset (range_mono i.isLt.le) ?_).symm.trans ?_
  · intro a b t
    simp only [mem_range] at b t
    simp [b,t,Fin.lt_def]
  · apply sum_congr rfl
    intro j e
    have z := mem_range.mp e
    have w := lt_of_lt_of_le z u
    simp [z,w,z.trans i.isLt,countsAt,Fin.lt_def]

end WilliamsSSE.Paper.Fast
end
