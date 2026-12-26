import Paper.BilateralCodes

/-!
# Renaming the letters of a one-step presentation
-/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Conjugacy
open scoped Classical
variable {G H K : Graph} {m n a b : ℕ}

theorem rename (e : G.V ≃ H.V) (h : ∀ i j, G.edge i j ↔ H.edge (e i) (e j)) :
    BlockEquivalent G H := by
  let F (x : G.X) : H.X := ⟨fun i => e (x.val i), fun i => (h _ _).mp (x.property i)⟩
  let B (y : H.X) : G.X := ⟨fun i => e.symm (y.val i), fun i => by
    apply (h _ _).mpr
    simpa only [Equiv.apply_symm_apply] using y.property i⟩
  let C : Code G H := {
    e := ⟨F,B,fun x => Subtype.ext (funext fun i => e.symm_apply_apply (x.val i)),
      fun y => Subtype.ext (funext fun i => e.apply_symm_apply (y.val i))⟩
    time := fun _ _ => rfl }
  exact ⟨C,⟨0,0,fun _ _ w => congrArg e w.zero⟩,
    ⟨0,0,fun _ _ w => congrArg e.symm w.zero⟩⟩

end WilliamsSSE.Paper.Conjugacy
end
