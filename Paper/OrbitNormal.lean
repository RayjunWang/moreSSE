import Paper.OrbitConvert
import Paper.OrbitWeightLift

/-! # Admissible scalar observations from integral phase data -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Orbit
open Matrix Finset _root_.WilliamsSSE.Paper.Oscillation Perron Williams.PositiveDelay
variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  {P : Matrix J J ℕ} {A : Matrix I I ℕ} {w x : J → ℝ} {r : ℝ} {m n q k N : ℕ}
  {ι : J → I} {y : I → ℤ} {j : J} {z : ℂ}

omit [Fintype J] [DecidableEq J] in
theorem int_height (v : ∀ i j, P i j ≤ m) : Height (ints P) m := by
  intro i j
  change (P i j : ℤ).natAbs ≤ _
  simpa using v i j

omit [DecidableEq J] in
theorem line_eigen (e : realM P *ᵥ x = r • x) (h : ∀ i j, P i j ≤ m) :
    Rep (line x) (r:ℂ) m := by
  refine ⟨ints P,int_height h,?_⟩
  funext i
  have t := congrArg Complex.ofReal (congrFun e i)
  simp only [mulVec,dotProduct,realM,map_apply,Pi.smul_apply,smul_eq_mul,Complex.ofReal_sum,
    Complex.ofReal_mul,Complex.ofReal_natCast] at t
  simpa only [mulVec,dotProduct,liftInt,ints,map_apply,Int.coe_castRingHom,Nat.coe_castRingHom,
    Int.cast_natCast,Pi.smul_apply,smul_eq_mul,line] using t

omit [DecidableEq J] in
theorem each_entry (x : J → ℝ) (h : ∀ i j, P i j ≤ m) (i j : J) :
    Rep (line x) (realM P i j) m := by
  have t := Rep.integer (line x) (P i j) (m:=m) (by simpa using h i j)
  simpa [realM] using t

omit [Fintype I] [DecidableEq J] in
theorem row_bound (ι : J → I) (v : ∀ i, Rep (line x) (z*w i) m) (i : I) :
    Rep (line x) (z*row ι w i) (Fintype.card J*m) := by
  rw [row,mul_sum]
  apply Rep.sum
  intro j
  split
  · exact v j
  rw [mul_zero]
  exact Rep.zero _ _

omit [DecidableEq J] in
theorem line_ne (p : Normal P r w x j) : line x ≠ 0 := by
  intro a
  have e := congrFun a j
  simp [line,p.top] at e

theorem positive_return (s : ∀ i j, 0 < (P^q) i j) : ∀ i j, 0 < (realM P^q) i j := by
  rw [realM_pow]
  intro i j
  change 0 < ((P^q) i j : ℝ)
  exact_mod_cast s i j

def weightCost (e m : ℕ) := e*rowCost e m

omit [Fintype I] in
theorem normal_row (p : Normal P r w x j) (h : ∀ i j, P i j ≤ m)
    (s : ∀ i j, 0 < (P^q) i j) (ι : J → I) :
    ∃ z : ℂ, z ≠ 0 ∧ Rep (line x) z (weightCost (Fintype.card J) m) ∧
      ∀ i, Rep (line x) (z*row ι w i) (weightCost (Fintype.card J) m) := by
  have g : Nonempty J := ⟨j⟩
  obtain ⟨z,t,v,y⟩ := weight_lift p.weight p.pos p.eigen
    (positive_return s) (line_eigen p.eigen h) (each_entry x h)
  exact ⟨z,t,v.up (Nat.le_mul_of_pos_left _ Fintype.card_pos),row_bound ι y⟩

end WilliamsSSE.Paper.Orbit
end
