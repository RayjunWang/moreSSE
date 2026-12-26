import Paper.RenewalLag

/-! # A two-slot presentation of the scalar module -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Renewal
open Williams WilliamsSSE.Bridge Polynomial Finset
variable {h k m d i : ℕ} {p : ℕ → ℕ} {f : Z}
open Williams.Restriction Williams.Restriction.Stable Williams.Congruence Matrix
open Williams.Congruence.Slots Williams.Restriction.Truncation
open WilliamsSSE.Rotation
variable {c : Z}

def diag (f : Z) : Matrix (Fin 2) (Fin 2) Z := !![f,0;0,1]
def marks (f : Z) := red f ∘ ![(1:Z),0]

theorem two_columns {M : Type} [AddCommGroup M] [Module Z M] {g : Fin 2 → M}
    (t : Model (diag f) g) : g 1 = 0 ∧ f • g 0 = 0 := by
  constructor
  · simpa [Marks.cols,Marks.ev,Matrix.col,diag,Fin.sum_univ_two] using congrFun t.kills 1
  · simpa [Marks.cols,Marks.ev,Matrix.col,diag,Fin.sum_univ_two] using congrFun t.kills 0

theorem diagonal_model (f : Z) : Model (diag f) (marks f) := by
  let g := generators (diag f)
  obtain ⟨z,y⟩ := two_columns (canonical (diag f))
  apply cyclic ![(1:Z),0] 0 rfl _ y
  · intro j
    change ![(1:Z),0] j • g 0 = g j
    fin_cases j <;> simp [g,z]
  funext j
  fin_cases j <;> simp [Marks.cols,Marks.ev,Matrix.col,diag,Fin.sum_univ_two,annihilates]

theorem based (w : f.coeff 0 = 1) : Elementary.layer (diag f) 0 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [diag,Elementary.layer,w]

theorem identifies {u z v : Z} (e : u*z = 1+v*f) :
    Marks.cols (marks f) (L u z) = times (red f u) ∘ marks f := by
  have y : 1-u*z = -(v*f) := by rw [e];ring
  funext i
  fin_cases i <;>
    simp [Marks.cols,Marks.ev,Matrix.col,L,Fin.sum_univ_two,marks,times_apply,
      reduce_smul,y]

end WilliamsSSE.Paper.Renewal
end
