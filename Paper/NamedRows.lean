import Paper.NamedReader

/-! # An executable enumeration of the points of exact period -/
set_option autoImplicit false
section
namespace WilliamsSSE.Paper.Named
open Williams Williams.PositiveDelay Williams.Components Stationary Matrix
open WilliamsSSE.Signed (Mat Chain)
variable {m n p k j q i N c d : ℕ} {A : Mat m m} {B : Mat n n} {D₁ : Mat p p}
  {U : Mat m n} {V : Mat n m} {P : Mat n p}
  {X : ZMat m n} {Y : ZMat n m} {Z : ZMat n p} {u v : SG.Vector N}
open Periods Orbits
variable [NeZero d]

abbrev Row (d : ℕ) (A : Mat m m) := Fin d → Fin m × Fin (Periods.ceiling A)

def signal (x : Row d A) : Signal d m := fun i => ((x i).1,(x i).2.val)

def legal (x : Row d A) : Bool :=
  decide ((∀ i, (x i).2.val < A (x i).1 (x (i+1)).1) ∧
    ∀ t : Fin d, (∀ i, signal (A:=A) x (i+t) = signal (A:=A) x i) → t = 0)

theorem legal_iff (x : Row d A) :
    legal (A:=A) x = true ↔ Fits A (signal (A:=A) x) ∧ Full (signal (A:=A) x) :=
  by rw [legal,decide_eq_true_eq]; exact Iff.rfl

def exactPoint (A : Mat m m) (d : ℕ) [NeZero d] :
    {x : Row d A // legal (A:=A) x=true} ≃ Exact d A where
  toFun x := ⟨⟨signal (A:=A) x.val,((legal_iff (A:=A) _).mp x.property).1⟩,
    ((legal_iff (A:=A) _).mp x.property).2⟩
  invFun x := ⟨fun i => ((x.val.val i).1,
    ⟨(x.val.val i).2,(x.val.property i).trans_le (entry_bound A _ _)⟩),
    (legal_iff (A:=A) _).mpr ⟨x.val.property,x.property⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl

@[instance_reducible] def points (d : ℕ) [NeZero d] (A : Mat m m) : Fintype (Exact d A) :=
  Fintype.ofEquiv _ (exactPoint A d)

end WilliamsSSE.Paper.Named
end
