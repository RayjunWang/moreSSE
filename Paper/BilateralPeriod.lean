import Paper.BilateralResidue

/-!
# Cyclic records are all the periodic points, including shorter orbits
-/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Conjugacy
open WilliamsSSE.Periods
open WilliamsSSE.Signed (Mat)
open scoped Classical Fin.CommRing Fin.NatCast
variable {m n r d : ℕ} [NeZero d] {A : Mat m m} {B : Mat n n} {C : Mat r r}

def recover (x : (edgeGraph A).X) (h : shift x d = x) : Point d A :=
  ⟨fun i => observed x i.val,fun i => by
    have e := observed_residue h (i.val + 1)
    rw [Int.cast_add,Int.cast_one,Int.cast_natCast,Fin.cast_val_eq_self] at e
    dsimp only
    rw [e]
    change (x.val i.val).2.2.val < A (x.val i.val).1 (x.val (i.val+1)).1
    rw [← show (x.val i.val).2.1 = (x.val (i.val+1)).1 from x.property i.val]
    exact (x.val i.val).2.2.isLt⟩

theorem recover_path (x : (edgeGraph A).X) (h : shift x d = x) :
    periodicPath (recover x h) = x := by
  apply observed_inj
  exact funext (observed_residue h)

def periodicEquiv (A : Mat m m) (d : ℕ) [NeZero d] :
    Point d A ≃ {x : (edgeGraph A).X // shift x d = x} where
  toFun x := ⟨periodicPath x,periodic_fixed x⟩
  invFun x := recover x.val x.property
  left_inv _ := periodic_inj (recover_path _ _)
  right_inv _ := Subtype.ext (recover_path _ _)

end WilliamsSSE.Paper.Conjugacy
end
