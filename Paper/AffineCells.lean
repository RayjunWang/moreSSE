import Paper.AffineTime

/-! # Matching blocks after renumbering two component cells -/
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

def cellEquiv {v : I → ℕ} (h : ∀ x, g x=i ↔ v x=j) : Cell g i ≃ Cell v j where
  toFun x := ⟨x.val,(h _).mp x.property⟩
  invFun y := ⟨y.val,(h _).mpr y.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

omit [Fintype I] [Fintype D] [DecidableEq I] [DecidableEq J] [DecidableEq D] in
theorem regraded_mul {u v : D → ℕ} {a : J → ℕ}
    (x : Filtered g h U) (y : Filtered h u R)
    (e : ∀ z, h z=i ↔ a z=j) (f : ∀ z, u z=i ↔ v z=j) :
    matched g u i (U*R) =
      ((matched g h i U).submatrix (Equiv.refl _) (cellEquiv e).symm *
        matched a v j R).submatrix (Equiv.refl _) (cellEquiv f) := by
  have z : matched a v j R =
      (matched h u i R).submatrix (cellEquiv e).symm (cellEquiv f).symm := rfl
  rw [matched_mul i x y,z,Matrix.submatrix_mul_equiv]
  rfl

theorem phase_pre (c : Phases g A p) (rb : Recurrent B) (s : Lag A B U V k)
    (b : Phases (advance g U) B p) (x : Mark B) :
    Same (atPhase c (pre s x))
      (pre (atPhase c (tagged rb s)).lag (atPhase b x)) := by
  have f (z : x.target) :
      advance g (U*x.U) z=0 ↔ advance (advance g U) x.U z=0 := by rw [advance_mul]
  refine _root_.WilliamsSSE.Paper.Joint.Same.symm (compare_targets
    (pre (atPhase c (tagged rb s)).lag (atPhase b x)) (atPhase c (pre s x))
    (cellEquiv f) rfl ?_)
  change matched g (advance g (U*x.U)) 0 (U*x.U) =
    (matched g (advance g U) 0 U * matched (advance g U) (advance (advance g U) x.U) 0 x.U).submatrix
      (Equiv.refl _) (cellEquiv f)
  have h : (advance g (U*x.U)) = advance (advance g U) x.U := advance_mul _ _ _
  have y : Filtered (advance g U) (advance g (U*x.U)) x.U := by rw [h];exact advancing _ _
  exact regraded_mul (advancing _ _) y (a:=advance g U)
    (fun _ => Iff.rfl) f

end WilliamsSSE.Paper.AffineLabels
end
