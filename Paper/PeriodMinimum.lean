import Paper.PeriodCutoff

/-!
# A finite computation of the least admissible cutoff
-/
set_option autoImplicit false
section
namespace WilliamsSSE.Paper.PeriodEstimate
open Matrix Polynomial
variable {I : Type} [Fintype I] [DecidableEq I]
  {M T P : Matrix I I ℂ} {z : ℂ} {x y : I → ℂ} {k n : ℕ}

open Filter Topology
variable {r : ℝ}

open Stationary Perron Signed Periods Streams Growth
variable {m d : ℕ} {A : Mat m m} {v w : Fin m → ℝ}

open Finset Williams.Components
variable {a a₀ p N : ℕ}

def tally (A : Mat m m) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k+1, d => trace (A^d) - ∑ j ∈ d.properDivisors, tally A k j

theorem tally_eq (A : Mat m m) (k d : ℕ) [NeZero d] (hd : d ≤ k) :
    tally A k d = count d A := by
  induction k generalizing d with
  | zero => exact (Nat.not_lt.mpr hd (NeZero.pos d)).elim
  | succ k ih =>
    have g : ∑ j ∈ d.properDivisors, tally A k j = excess A d := by
      apply sum_congr rfl
      intro j hj
      let : NeZero j := ⟨(Nat.pos_of_mem_properDivisors hj).ne'⟩
      have q := (Nat.mem_properDivisors.mp hj).2
      rw [ih j (by omega),exact_count]
    rw [tally,g,orbit_identity,Nat.add_sub_cancel,count_orbits,orbitCount,mul_comm]

def orbits (A : Mat m m) (d : ℕ) := tally A d d / d

theorem orbits_eq (A : Mat m m) (d : ℕ) [NeZero d] : orbits A d = orbitCount A d := by
  rw [orbits,tally_eq _ _ _ le_rfl,count_orbits,Nat.mul_div_cancel _ (NeZero.pos d)]
  rfl

def lastMissing (A : Mat m m) (L : ℕ) :=
  max 2 ((range (L+1)).sup fun j => if tally A j j = 0 then j else 0)

theorem cutoff_iff {L : ℕ} (t : SG.Tail A L) :
    lastMissing A L ≤ N ↔ 2 ≤ N ∧ SG.Tail A N := by
  rw [lastMissing,max_le_iff,Finset.sup_le_iff]
  refine and_congr_right fun _ => ?_
  constructor
  · intro h d hd g
    by_cases u : L < d
    · exact t d u
    have b := h d (mem_range.mpr (by omega))
    rw [tally_eq _ _ _ le_rfl] at b
    by_contra! f
    rw [if_pos (Nat.eq_zero_of_le_zero f)] at b
    exact g.not_ge b
  intro h d _
  split
  next e =>
    by_contra! f
    let : NeZero d := ⟨by omega⟩
    rw [tally_eq _ _ _ le_rfl] at e
    exact (h d f).ne' e
  exact Nat.zero_le _

def leastCut (A : Mat m m) := lastMissing A (Primitive.cutoff (m*m+m*m))

theorem least_cut (a : PrimitiveGraph A) (u : ¬ (m = 1 ∧ A = 1)) :
    IsLeast {j : ℕ | 2 ≤ j ∧ SG.Tail A j} (leastCut A) := by
  have h := Primitive.quadratic_tail a u
  exact ⟨(cutoff_iff h).mp le_rfl,fun _ hj => (cutoff_iff h).mpr hj⟩

end WilliamsSSE.Paper.PeriodEstimate
end
