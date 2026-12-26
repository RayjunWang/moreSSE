import Paper.OrderOutput

/-! # Using the given order basis itself when the idempotent is one -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.OrderLocalization
open WilliamsSSE.Order Corner Module
variable {E : Type} [Ring E] [Algebra ℚ E] {Λ : Subring E} {z e f : E}
  {s d r n : ℕ} {o : Basis (Fin s) ℚ E}
  {b : Basis (Fin n) ℚ (part e)} {c : Basis (Fin n) ℚ (part f)}

def regularEquiv (E : Type) [Ring E] [Algebra ℚ E] : E ≃ₗ[ℚ] part (1:E) where
  toFun x := ⟨x,mul_one x⟩
  invFun x := x.val
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def fullBasis (o : Basis (Fin s) ℚ E) := o.map (regularEquiv E)

theorem full_repr (o : Basis (Fin s) ℚ E) (x : part (1:E)) :
    (fullBasis o).repr x = o.repr x.val := by
  rw [fullBasis,Basis.map_repr]
  rfl

theorem full_data (u : Forms.Integral Λ.toAddSubgroup o) :
    Data Λ o 1 (fullBasis o) := by
  refine ⟨u,one_mul _,Λ.one_mem,fun i => ?_,fun x hx i => ?_⟩
  · rw [fullBasis,Basis.map_apply]
    exact u.1 i
  rw [full_repr]
  exact u.2 x.val hx i

theorem generators (a : Central Λ z) (u : Forms.Integral Λ.toAddSubgroup o)
    (p : Input Λ z o d r) :
    ∃ T : List (ringAt a)ˣ, Generates T ∧
      T.map (fun v i => o.repr v.val.val i) =
        values (Local.coeff o z) d r (model o (fullBasis o)) (o.repr 1) := by
  obtain ⟨T,g,w⟩ := code_spec a p (full_data u)
  refine ⟨T,g,?_⟩
  have h : coordinates a (fullBasis o) =
      (fun v i => o.repr v.val.val i) := by
    funext v i
    unfold coordinates
    rw [full_repr]
  rw [h,full_repr] at w
  exact w

end WilliamsSSE.Paper.OrderLocalization
end
