import Paper.RenewalPencil

/-! # Explicit column and relation lifts for a scalar unit -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Renewal
open Williams WilliamsSSE.Bridge Polynomial Finset
variable {h k m d i : ℕ} {p : ℕ → ℕ} {f : Z}
open Williams.Restriction Williams.Restriction.Stable Williams.Congruence Matrix
open Williams.Congruence.Slots Williams.Restriction.Truncation
open WilliamsSSE.Rotation
variable {c : Z}

variable {u z v : Z}

def J (f u v z : Z) : Matrix (Fin 2) (Fin 2) Z := !![u,-v;-f,z]
def rightLift (v c : Z) := root 1 0 (-c) * root 0 1 (-v) * root 1 0 (-X)

theorem J_eq (e : u*z = 1+v*f) : L u z * diag f = diag f * J f u v z := by
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [L,J,diag,Matrix.mul_apply,Fin.sum_univ_two,e,mul_comm]

theorem J_det (e : u*z = 1+v*f) : (J f u v z).det = 1 := by
  simp [J,Matrix.det_fin_two,e]

theorem J_product (a : u = 1+v*X) (e : f-X = u*c) :
    J f u v (1+v*c) =
      ((1 : Matrix (Fin 2) (Fin 2) Z)+Matrix.single 1 0 (-c)) *
      (1+Matrix.single 0 1 (-v)) * (1+Matrix.single 1 0 (-X)) := by
  have w : f = X+u*c := by rw [← e];ring
  rw [w,a]
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [J,Matrix.mul_apply,Fin.sum_univ_two,Matrix.single_apply,Matrix.one_apply] <;> ring

theorem J_displays (a : u = 1+v*X) (e : f-X = u*c) :
    Displays ids (rightLift v c) (J f u v (1+v*c)) := by
  rw [J_product a e]
  have r := Displays.elementary (R:=Z) ids (by decide : (1 : Fin 2) ≠ 0)
  have s := Displays.elementary (R:=Z) ids (by decide : (0 : Fin 2) ≠ 1)
  exact ((r _).mul (s _)).mul (r _)

theorem J_stable (a : u = 1+v*X) (e : f-X = u*c) :
    Elementary.StableWord (J f u v (1+v*c)) := by
  rw [J_product a e]
  intro l
  have r := Displays.elementary (R:=Z) l (by decide : (1 : Fin 2) ≠ 0)
  have s := Displays.elementary (R:=Z) l (by decide : (0 : Fin 2) ≠ 1)
  exact ⟨_,((r _).mul (s _)).mul (r _)⟩

theorem unit_eq (hd : 0 < d) : unitPoly d = 1 + X^(d-1)*X := by
  rw [unitPoly,← pow_succ,Nat.sub_add_cancel hd]

def scalarPair (hd : 0 < d) (e : f-X = unitPoly d * c) :
    Bridge.Pair (diag f) (diag f) (times (red f (unitPoly d)) ∘ marks f) (marks f) where
  L := L (unitPoly d) (partner d c)
  D := J f (unitPoly d) (X^(d-1)) (partner d c)
  eqn := J_eq (pair hd e)
  det := detL _ _
  det' := J_det (pair hd e)
  act := identifies (pair hd e)
  left := stableL _ _
  right := J_stable (unit_eq hd) e

end WilliamsSSE.Paper.Renewal
end
