import Paper.JointSumTest

/-! # The product of the marked classes, including vacant levels -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Joint
open Williams Williams.Components Williams.Action Matrix

variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
  [DecidableEq I] [DecidableEq J] [DecidableEq K]
  {g : I → ℕ} {h : J → ℕ} {d : K → ℕ} {n m l k : ℕ}
  {A P : Matrix I I ℕ} {B Q : Matrix J J ℕ} {C : Matrix K K ℕ}
  {H U : Matrix I J ℕ} {V Y : Matrix J I ℕ}
  {R : Matrix J K ℕ} {S : Matrix K J ℕ}
open Actions
variable {E F : Type}

def grouped (v : ∀ x, g x < m) : (Σ i : Fin m, Cell g i.val) ≃ I where
  toFun x := x.2.val
  invFun x := ⟨⟨g x,v x⟩,x,rfl⟩
  left_inv := by
    rintro ⟨⟨i,t⟩,x,h⟩
    change g x = i at h
    subst i
    rfl
  right_inv _ := rfl

omit [Fintype I] [DecidableEq I] in
theorem regroup (v : ∀ x, g x < m) (A : Matrix I I ℕ) :
    (onLevel g g A).submatrix (grouped v) (grouped v) =
      blockDiagonal' (fun i : Fin m => block g i i A) := by
  ext ⟨i,x⟩ ⟨j,y⟩
  by_cases e : i=j
  · subst j
    rw [blockDiagonal'_apply_eq]
    simp [grouped,onLevel,x.property,y.property,block]
  rw [blockDiagonal'_apply_ne _ _ _ e]
  simp [grouped,onLevel,x.property,y.property,show i.val ≠ j.val from fun h => e (Fin.ext h)]

theorem independent_move (e : J ≃ I) (p : E → Mark (A.submatrix e e))
    (t : Independent p) : ∃ f : E → Mark A, Independent f := by
  have r : ∃ f : E → Mark ((A.submatrix e e).submatrix e.symm e.symm), Independent f :=
    ⟨fun i => moved (p i) e.symm,
      fun i j w => t i j ((rename_test (p i) (p j) e.symm (.refl _) (.refl _)).mp w)⟩
  rw [show (A.submatrix e e).submatrix e.symm e.symm = A by simp [Matrix.submatrix_submatrix]] at r
  exact r

variable {G : Fin m → Type}

theorem all_grades (v : ∀ i, g i < m)
    (u : ∀ i : Fin m, Classifier (block g i i A) (G i)) :
    ∃ p : ((i : Fin m) → G i) → Mark (onLevel g g A), Independent p := by
  let D := fun i : Fin m => block g i i A
  have t : ∃ p : ((i : Fin m) → G i) → Mark (blockDiagonal' D), Independent p := by
    choose f h using fun (i : Fin m) => (u i).onto
    refine ⟨fun x => together (D:=D) (fun i => f i (x i)),fun x y w => funext fun i => ?_⟩
    have a := recover (D:=D) (fun j => f j (x j)) (fun j => f j (y j)) w i
    exact (h i _).symm.trans (((u i).test _ _).mp a |>.trans (h i _))
  unfold D at t
  rw [← regroup v A] at t
  obtain ⟨p,z⟩ := t
  exact independent_move (grouped v) p z

end WilliamsSSE.Paper.Joint
end
