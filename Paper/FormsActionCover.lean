import Paper.FormsIntegerGrid

/-! # Every integral representation of the order is covered -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Forms.IntegralAction
open Module Matrix WilliamsSSE.Lattice WilliamsSSE.Order
open WilliamsSSE.Paper.Forms
variable {E : Type} [Ring E] [Algebra ℚ E] {Λ : Subring E}
variable {s n g : ℕ} {o : Basis (Fin s) ℚ E} {h : Integral Λ.toAddSubgroup o}

def action (h : Integral Λ.toAddSubgroup o) (f : Λ →+* Square n) :
    E →ₐ[ℚ] Endo (Fin n → ℚ) :=
  Matrix.toLinAlgEquiv'.toAlgHom.comp (lift h ((rational n).comp f))

theorem action_at (h : Integral Λ.toAddSubgroup o) (f : Λ →+* Square n) (u : Λ) :
    action h f u.val = Matrix.toLinAlgEquiv' (rational n (f u)) := by
  change Matrix.toLinAlgEquiv' (lift h ((rational n).comp f) u.val) = _
  rw [lift_at]
  rfl

def data (h : Integral Λ.toAddSubgroup o) (f : Λ →+* Square n) :
    Tuple (Option (Fin s)) n
  | none => 1
  | some i => f (member h i)

theorem data_eq (h : Integral Λ.toAddSubgroup o) (f : Λ →+* Square n) :
    tuple (marked o 1 (action h f)) (standard n) = data h f := by
  funext i
  cases i with
  | none =>
    rw [tuple,marked,map_one,same,data]
  | some i =>
    rw [tuple,marked,data]
    rw [show action h f (o i) = _ from action_at h f (member h i),table_standard]

theorem action_covered [IsSemisimpleRing E] (h : Integral Λ.toAddSubgroup o)
    (p : ProductBound o g) (f : Λ →+* Square n) : Covered (limit s n g) (data h f) := by
  rw [← data_eq]
  refine semisimple h p (action h f) ?_ (integral n)
  intro a l
  rw [show action h f a = _ from action_at h f ⟨a,l⟩]
  exact preserves _

theorem uniform [IsSemisimpleRing E] (h : Integral Λ.toAddSubgroup o)
    (f : Λ →+* Square n) :
    Covered (limit s n (entriesBound (structureTable o))) (data h f) :=
  action_covered h (products h) f

end WilliamsSSE.Paper.Forms.IntegralAction
end
