import Paper.AffineGrades

/-! # Componentwise restriction commutes with pullback up to renumbering -/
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

theorem along (a : Filtered g g A) (s : Lag A B U V k)
    (e : ∀ y, advance g U y=i ↔ h y=j) :
    Lag (block g i i A) (block h j j B)
      ((matched g (advance g U) i U).submatrix (Equiv.refl _) (cellEquiv e).symm)
      ((matched (advance g U) g i V).submatrix (cellEquiv e).symm (Equiv.refl _)) k :=
  Corners.lag_change (s.restrict a (s.order a).1 (advancing g U) (s.order a).2 i)
    (Equiv.refl _) (cellEquiv e).symm

theorem restrict_pre (a : Filtered g g A) (s : Lag A B U V k) (b : Filtered h h B)
    (e : ∀ y, advance g U y=i ↔ h y=j) (x : Mark B) :
    Same (part a (pre s x) i) (pre (along a s e) (part b x j)) := by
  have f (z : x.target) : advance g (U*x.U) z=i ↔ advance h x.U z=j := by
    rw [advance_mul]
    exact advance_cell (s.order a).1 b e x z
  have y : Filtered (advance g U) (advance g (U*x.U)) x.U := by
    rw [advance_mul]
    exact advancing _ _
  exact _root_.WilliamsSSE.Paper.Joint.Same.symm (compare_targets
    (pre (along a s e) (part b x j)) (part a (pre s x) i) (cellEquiv f) rfl
    (regraded_mul (advancing g U) y e f))

end WilliamsSSE.Paper.AffineLabels
end
