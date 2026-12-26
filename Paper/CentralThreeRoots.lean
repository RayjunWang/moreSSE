import Paper.CentralModels

/-! # Exact real root counts and the two numerical rank limits -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Central
open Williams Williams.Components Williams.PositiveDelay Williams.StationaryTriangles
open WilliamsSSE.Signed (Mat)
open Matrix Polynomial NumberField
open Criteria
variable {n : ℕ} {A : Mat n n} {g : Fin n → ℤ}

namespace Model7

def residual (t : ℝ) := t^7-(-1+17*t+33*t^2+28*t^3+23*t^4)

theorem real :
    ∃ x y z : ℝ, x < 0 ∧ 0 < y ∧ y < 1 ∧ 1 < z ∧ realRoots Model7.A = {x,y,z} := by
  have a : Continuous residual := by unfold residual; fun_prop
  obtain ⟨x,_,p,b⟩ := rising (a:=-4) (b:=0) residual a
    (by norm_num) (by norm_num [residual]) (by norm_num [residual])
  obtain ⟨y,q,r,c⟩ := rising (a:=0) (b:=1) (fun x => -residual x) a.neg
    (by norm_num) (by norm_num [residual]) (by norm_num [residual])
  obtain ⟨z,s,_,d⟩ := rising (a:=1) (b:=5) residual a
    (by norm_num) (by norm_num [residual]) (by norm_num [residual])
  have u := (relation x).mpr (sub_eq_zero.mp b)
  have v := (relation y).mpr (sub_eq_zero.mp (neg_eq_zero.mp c))
  have w := (relation z).mpr (sub_eq_zero.mp d)
  refine ⟨x,y,z,p,q,r,s,?_⟩
  ext t
  rw [cyclic.root_iff (by decide),Finset.mem_insert,Finset.mem_insert,Finset.mem_singleton]
  constructor
  · intro e
    rcases lt_or_ge t 0 with k|k
    · exact .inl (le_antisymm (negative_le u e k) (negative_le e u p))
    right
    rcases le_or_gt t 1 with l|l
    · exact .inl (le_antisymm (small_le v e q.le l) (small_le e v k r.le))
    · exact .inr (le_antisymm (large_le w e s) (large_le e w l))
  · rintro (rfl|rfl|rfl)
    · exact u
    · exact v
    · exact w

end Model7

theorem limits : limit Model5.A = 2 ∧ rankLimit Model7.A 2 = 5 := by
  obtain ⟨x,_,e⟩ := Model5.real
  obtain ⟨a,b,c,p,q,r,s,f⟩ := Model7.real
  have i : a ≠ b := by linarith
  have j : a ≠ c := by linarith
  have k : b ≠ c := by linarith
  norm_num [rankLimit,limit,e,f,i,j,k]

end WilliamsSSE.Paper.Central
end
