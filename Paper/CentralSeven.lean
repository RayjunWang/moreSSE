import Paper.CentralVanish7
import Paper.CentralClassification
import Paper.CentralMarker

/-! # The seven-state Kim–Roush example -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Central
open Williams Williams.Components Williams.PositiveDelay Williams.StationaryTriangles
open WilliamsSSE.Signed (Mat)
open Second Matrix Finset
open scoped Fin.CommRing Fin.NatCast

namespace Model7

def run (m : ℕ) : Fin 7 := if m%3=1 then 0 else if m%3=0 then 2 else 1

def tour (d i : ℕ) : Fin 7 :=
  if i=0 then 4 else if i=1 then 6 else if i=2 ∧ d%3≠0 then 5 else run (d-i)

theorem late {d i : ℕ} (h : 2 < i) : tour d i=run (d-i) := by
  rw [tour,if_neg (by omega),if_neg (by omega),if_neg (by omega)]

theorem transition {d i : ℕ} (h : i+1 < d) : 0 < A (run (d-i)) (run (d-(i+1))) := by
  unfold run
  split_ifs <;> first | decide +kernel | omega

theorem follow {d i : ℕ} (h : i+1 < d) : 0 < A (tour d i) (tour d (i+1)) := by
  by_cases f : i=0
  · subst i
    change 0 < A 4 6
    decide +kernel
  by_cases g : i=1
  · subst i
    change 0 < A 6 (tour d 2)
    rw [tour,if_neg (by decide),if_neg (by decide)]
    split
    · decide +kernel
    rw [run,if_pos (by omega)]
    decide +kernel
  rw [late (i:=i+1) (by omega)]
  rw [tour,if_neg f,if_neg g]
  split
  · unfold run
    split_ifs <;> decide +kernel
  exact transition h

theorem tail : SG.Tail A 2 := by
  intro d _ h
  apply marker h (tour d)
  · intro i p _
    change tour d i ≠ 4
    rw [tour,if_neg p.ne']
    unfold run
    split_ifs <;> decide +kernel
  · exact fun _ w => follow w
  · change 0 < A (tour d (d-1)) 4
    rw [tour,if_neg (by omega),if_neg (by omega),if_neg (by omega),run,if_pos (by omega)]
    decide +kernel

theorem result : Classified A B :=
  classification
    ⟨inferInstance,9,by decide,fun i j => (A_positive i j).ne'⟩
    ⟨inferInstance,9,by decide,fun i j => (B_positive i j).ne'⟩
    sparse tail unimodular vanishing route_eq crossA crossB delay_eq value

end Model7

end WilliamsSSE.Paper.Central
end

