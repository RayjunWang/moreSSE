import Paper.FactorDiag

/-! # A third slot fixes the sum of each row -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Factorial
open Williams WilliamsSSE.Bridge Polynomial
open Williams.Restriction Williams.Restriction.Stable Williams.Restriction.Truncation
open Williams.Layer Symbols
variable {N n j m k : ℕ} {u v z : Z} {R : Type} [CommRing R]
variable (a : SG.Vector N)
open Williams.Congruence Matrix

abbrev Slot := Fin 2 ⊕ Unit
abbrev M3 := Matrix Slot Slot Z

theorem fresh (i : Fin 2) : Rotation.ids i ≠ 2 := i.isLt.ne
def places := extend Rotation.ids 2 fresh

def arm : Matrix (Fin 2) Unit Z := Matrix.of fun i _ => 1-(pair a i 0+pair a i 1)

def triple : M3 := left (pair a) (arm a)

theorem arm_low (i : Fin 2) (j : Unit) : reduce (N+1) (arm a i j) = 0 := by
  rw [arm,of_apply,map_sub,map_add,map_one,pair_entry,pair_entry]
  fin_cases i <;> simp [Matrix.one_apply]

theorem triple_lift : Saturation.Lift places (price (N+1) (x a)) (triple a) :=
  (pair_lift a).cut 2 fresh (arm_low a)

theorem triple_low : (reduce (N+1)).mapMatrix (triple a) = 1 :=
  (triple_lift a).low (relative (Nat.succ_pos _) _).1

theorem triple_high (i : Slot) : reduce (N+1+(N+1)) (triple a i i) = 1 := by
  cases i with
  | inl i => exact pair_high a i
  | inr j => simp [triple,left]

theorem fixes (i : Slot) : ∑ j, triple a i j = 1 := by
  cases i with
  | inl i =>
    simp [Fintype.sum_sum_type,Fin.sum_univ_two,triple,left,arm]
  | inr j => simp [Fintype.sum_sum_type,triple,left]

def bits (N : ℕ) := 7*cost N+12

theorem all_size (hn : 0 < N) (i j : Slot) :
    (triple a i j).natDegree ≤ 6*N ∧ Small (7*cost N+11) (triple a i j) := by
  have g := pair_size a hn
  cases i with
  | inl i =>
    cases j with
    | inl j => exact ⟨(g i j).1,(g i j).2.bigger (by omega)⟩
    | inr j =>
      change (1-(pair a i 0+pair a i 1)).natDegree ≤ 6*N ∧
        Small (7*cost N+11) (1-(pair a i 0+pair a i 1))
      have r := (g i 0).2.add (g i 1).2
      exact ⟨(natDegree_sub_le _ _).trans (max_le (by simp)
        ((natDegree_add_le _ _).trans (max_le (g i 0).1 (g i 1).1))),
        (Small.one _).sub r⟩
  | inr i =>
    cases j with
    | inl j => simpa [triple,left] using (Small.zero (7*cost N+11))
    | inr j => simpa [triple,left] using (Small.one (7*cost N+11))

theorem difference_size (hn : 0 < N) (i j : Slot) :
    ((1-triple a) i j).natDegree ≤ 6*N ∧ Small (bits N) ((1-triple a) i j) := by
  have g := all_size a hn i j
  rw [Matrix.sub_apply,one_apply]
  refine ⟨(natDegree_sub_le _ _).trans (max_le ?_ g.1),Small.sub ?_ g.2⟩
  · split <;> simp
  split
  · exact Small.one _
  exact Small.zero _

end WilliamsSSE.Paper.Factorial
end
