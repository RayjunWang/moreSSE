import Paper.CountTable

/-! # One binary choice for each available orbit transposition -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Machine
open Polynomial
variable {X Y Z : Type} {n f g a b : X → ℕ}
variable {Γ : View X} {Δ : View Y} {Θ : View Z}
open Finset WilliamsSSE.Periods Matrix
variable {m N : ℕ} {A : Matrix (Fin m) (Fin m) ℕ} {x : SG.Vector N} {i : Fin N}

def toggleEntry (A : Matrix (Fin m) (Fin m) ℕ) (i : Fin N) : SG.Vector N :=
  if i.val+1 < count (i.val+1) A then SG.sign N (i.val+1) else 0

def toggles (A : Matrix (Fin m) (Fin m) ℕ) (t : Fin N → Fin 2) : SG.Vector N :=
  ∑ i : Fin N, if t i=0 then 0 else toggleEntry A i

theorem toggleEntry_add (A : Matrix (Fin m) (Fin m) ℕ) (i : Fin N) (a b : Fin 2) :
    (if a+b=0 then 0 else toggleEntry A i) = (if a=0 then 0 else toggleEntry A i) +
      (if b=0 then 0 else toggleEntry A i) := by
  have c : toggleEntry A i + toggleEntry A i = 0 := by
    unfold toggleEntry
    split
    · exact SG.twice _ _
    · exact zero_add _
  fin_cases a <;> fin_cases b <;> simp [show (1:Fin 2)+1=0 from rfl,c]

theorem toggles_add (A : Matrix (Fin m) (Fin m) ℕ) (s t : Fin N → Fin 2) :
    toggles A (s+t) = toggles A s + toggles A t := by
  unfold toggles
  rw [← Finset.sum_add_distrib]
  exact sum_congr rfl fun _ _ => toggleEntry_add ..

theorem toggles_zero (A : Matrix (Fin m) (Fin m) ℕ) :
    toggles A (0 : Fin N → Fin 2) = 0 := by simp [toggles]

theorem toggles_neg (A : Matrix (Fin m) (Fin m) ℕ) (s : Fin N → Fin 2) :
    toggles A (-s) = -toggles A s := by
  apply eq_neg_of_add_eq_zero_left
  rw [← toggles_add,neg_add_cancel,toggles_zero]

theorem toggles_one (A : Matrix (Fin m) (Fin m) ℕ) (i : Fin N) :
    toggles A (Pi.single i 1) = toggleEntry A i := by
  unfold toggles
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ t
    rw [Pi.single_eq_of_ne t,if_pos rfl]
  · simp

theorem toggles_mem (A : Matrix (Fin m) (Fin m) ℕ) (t : Fin N → Fin 2) :
    toggles A t ∈ SG.group A N := by
  apply AddSubgroup.sum_mem
  intro i _
  unfold toggleEntry
  split
  · exact AddSubgroup.zero_mem _
  split
  · exact SG.sign_mem A i (by assumption)
  exact AddSubgroup.zero_mem _

end WilliamsSSE.Paper.Machine
end
