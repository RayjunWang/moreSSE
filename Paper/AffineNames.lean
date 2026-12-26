import Paper.AffineBalance

/-! # Comparisons tolerate independent names on the receiving graph -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.AffineLabels
open Williams Williams.Components Matrix Stationary _root_.WilliamsSSE.Paper.Joint
open WilliamsSSE.Signed (Mat)
variable {I J D : Type} [Fintype I] [Fintype J] [Fintype D]
    [DecidableEq I] [DecidableEq J] [DecidableEq D] {m n p k d q N K i j : ℕ}
    {A : Matrix I I ℕ} {B : Matrix J J ℕ} {C : Matrix D D ℕ}
    {U : Matrix I J ℕ} {V : Matrix J I ℕ} {R : Matrix J D ℕ} {S : Matrix D J ℕ}
    {g : I → ℕ} {h : J → ℕ}

theorem compare_targets (x y : Mark A) (f : y.target ≃ x.target)
    (c : y.B=x.B.submatrix f f) (e : y.U=x.U.submatrix (Equiv.refl I) f) :
    Same x y := by
  unfold _root_.WilliamsSSE.Paper.Joint.Same
  rw [c,e]
  exact (compare_names (V:=x.V) (H':=x.U) (Equiv.refl _) f (Equiv.refl _)).mpr
    (Same.self x)

def renumber (A : Matrix I I ℕ) (e : J ≃ I) (a : Labels (A.submatrix e e)) : Labels A where
  G := a.G
  c := Classifier.move e a.c

theorem move_pre {I' J' : Type} [Fintype I'] [Fintype J'] [DecidableEq I'] [DecidableEq J']
    (e : I' ≃ I) (f : J' ≃ J) (s : Lag A B U V k) (x : Mark B) :
    Same (moved (pre s x) e) (pre (Corners.lag_change s e f) (moved x f)) := by
  refine compare_targets (moved (pre s x) e) (pre (Corners.lag_change s e f) (moved x f))
    (Equiv.refl x.target) rfl ?_
  change U.submatrix e f * x.U.submatrix f (Equiv.refl _) =
    (U*x.U).submatrix e (Equiv.refl _)
  rw [Matrix.submatrix_mul_equiv]

theorem rename_preserves {I' J' : Type} [Fintype I'] [Fintype J'] [DecidableEq I'] [DecidableEq J']
    (e : I' ≃ I) (f : J' ≃ J) (s : Lag A B U V k)
    (a : Labels (A.submatrix e e)) (b : Labels (B.submatrix f f))
    (t : Preserves a b (Corners.lag_change s e f)) :
    Preserves (renumber A e a) (renumber B f b) s := by
  intro x y z w h
  exact (replace a (move_pre e f s x) (move_pre e f s y) (move_pre e f s z)
    (move_pre e f s w)).mpr (t (moved x f) (moved y f) (moved z f) (moved w f) h)

end WilliamsSSE.Paper.AffineLabels
end
