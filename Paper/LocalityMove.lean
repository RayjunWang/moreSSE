import Paper.LocalityCharge

/-! # Equal charges for simultaneous changes of basis -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Locality
open Williams Williams.StationaryTriangles WilliamsSSE.Calm WilliamsSSE.Bridge
open Matrix Polynomial WilliamsSSE.Delay WilliamsSSE.Elementary Filter
variable {I : Type} [Fintype I] [DecidableEq I] {M : Type} [AddCommGroup M] [Module Z M]
  {N m k d w H : ℕ} {A B D C E T : Block I} {a b : I → M}
  {s : I → ℤ} {P Q : Matrix I I Z}

omit [DecidableEq I] in
theorem walk_mul (p : Flat s C) (a : Walk s A) : Walk s (C*A) := by
  intro i j n
  by_contra e
  apply n
  refine Finset.sum_eq_zero fun y _ => ?_
  by_cases t : C i y = 0
  · exact mul_eq_zero_of_left t _
  have x : A y j = 0 := by
    by_contra h
    exact e ((p _ _ t).trans_le (a y j h))
  exact mul_eq_zero_of_right _ x

omit [DecidableEq I] in
theorem near_mul (p : Flat s C) (e : Near N s A B) : Near N s (C*A) (C*B) := by
  intro i j b
  apply Finset.sum_congr rfl
  intro y _
  by_cases t : C i y = 0
  · simp [t]
  rw [p _ _ t] at b
  exact congrArg (C i y * ·) (e y j b)

theorem step (N : ℕ) (f : D*T = A) (g : T*D = B) (h : Model (turn A) a)
    (e : Fin m ≃ I) :
    Bridge.price (SG.rule N) (A.submatrix e e) (B.submatrix e e)
      (a ∘ e) (Marks.cols a (cm D) ∘ e) =
        (SG.rule N).cost (D.submatrix e e) (T.submatrix e e) := by
  have r := Charge.step (SG.rule N) (D.submatrix e e) (T.submatrix e e) (a ∘ e)
  rw [Matrix.submatrix_mul_equiv,Matrix.submatrix_mul_equiv,
      show cm (D.submatrix e e) = (cm D).submatrix e e from rfl,
      Bridge.rename,f,g] at r
  exact r.price_eq (numbered h e)

theorem mirror (l : Flat s C) (r : Flat s D) (v : D*C=1) (w : Walk s A) (y : Walk s B)
    (near : Near N s A B) (p : Model (turn A) a) (q : Model (turn B) b)
    (h : Link N (C*A*D) (C*B*D) (Marks.cols a (cm D)) (Marks.cols b (cm D))) :
    Link N A B a b := by
  refine ⟨p,q,fun e => ?_⟩
  have f : D*(C*A) = A := by rw [← Matrix.mul_assoc,v,Matrix.one_mul]
  have g : D*(C*B) = B := by rw [← Matrix.mul_assoc,v,Matrix.one_mul]
  have a₁ := walk_mul l w
  have a₂ := walk_mul l y
  have a₃ := near_mul l near
  have z := price (N:=N) (h:=s ∘ e) (f₂:=s ∘ e) (U:=D.submatrix e e) (V:=(C*A).submatrix e e)
    (W:=(C*B).submatrix e e) (fun _ _ => r _ _) (fun _ _ => a₁ _ _) (fun _ _ => a₂ _ _)
    (fun _ _ => a₃ _ _)
  have x := price_add (SG.rule N) (numbered p e) (numbered h.src e) (numbered h.dst e)
  rw [h.free,add_zero,step N f rfl p] at x
  rw [← add_left_inj ((SG.rule N).cost (D.submatrix e e) ((C*B).submatrix e e)),
    zero_add,← step N g rfl q,← price_add _ (numbered p e) (numbered q e) (numbered h.dst e),
    x,z,step N g rfl q]

end WilliamsSSE.Paper.Locality
end
