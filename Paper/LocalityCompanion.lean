import Paper.LocalityBands

/-! # Agreement through level N suffices for basis transport -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Locality
open Williams Williams.StationaryTriangles WilliamsSSE.Calm WilliamsSSE.Bridge
open Matrix Polynomial WilliamsSSE.Delay WilliamsSSE.Elementary Filter
variable {I : Type} [Fintype I] [DecidableEq I] {M : Type} [AddCommGroup M] [Module Z M]
  {N m k d w H : ℕ} {A B D C E T : Block I} {a b : I → M}
  {s : I → ℤ} {P Q : Matrix I I Z}

def Agree (N : ℕ) (P Q : Matrix I I Z) : Prop :=
  ∀ i ≤ N, layer P i = layer Q i

theorem companion_near (h : Agree N P Q) :
    Near N height (companion H P) (companion H Q) := by
  intro i j b
  have e : bank H (lane P) i.1 j.1 = bank H (lane Q) i.1 j.1 := by
    change (if height j=0 then lane P (height i) else 0) =
      if height j=0 then lane Q (height i) else 0
    unfold lane
    split_ifs
    · rw [h _ (by omega)]
    all_goals rfl
  change (down H I i.1 j.1 + bank H (lane P) i.1 j.1) i.2 j.2 =
    (down H I i.1 j.1 + bank H (lane Q) i.1 j.1) i.2 j.2
  rw [e]

theorem transport (l : C*D=1) (r : D*C=1) (h : Agree N P Q)
    (x : Model (turn (companion H P)) (labels H a))
    (y : Model (turn (companion H Q)) (labels H b))
    (v : Link N (companion H (cm C*P*cm D)) (companion H (cm C*Q*cm D))
      (labels H (Marks.cols a (cm D))) (labels H (Marks.cols b (cm D)))) :
    Link N (companion H P) (companion H Q) (labels H a) (labels H b) := by
  refine mirror (is_flat C) (is_flat D) (undo r)
    (bounded H (lane_pos P)).walk (bounded H (lane_pos Q)).walk (companion_near h) x y ?_
  rw [conjugate l,conjugate l,copy_labels,copy_labels]
  exact v

end WilliamsSSE.Paper.Locality
end
