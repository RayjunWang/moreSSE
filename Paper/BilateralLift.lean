import Paper.BilateralCopies

/-!
# The conjugacy implementing the split
-/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Conjugacy
open scoped Classical

variable {L : Type} [Fintype L] (G : Graph) (f : G.V → L)

def extend (x : G.X) : (split G f).X :=
  ⟨fun i => ⟨(x.val i, f (x.val (i+1))), x.val (i+1), x.property i, rfl⟩,
    fun i => ⟨x.property i,rfl⟩⟩

def project (x : (split G f).X) : G.X :=
  ⟨fun i => (x.val i).val.1, fun i => (x.property i).1⟩

def lift : Code G (split G f) where
  e := {
    toFun := extend G f
    invFun := project G f
    left_inv := fun _ => rfl
    right_inv := fun x => Subtype.ext (funext fun i =>
      Subtype.ext (Prod.ext rfl (x.property i).2)) }
  time x k := by
    apply Subtype.ext
    funext i
    apply Subtype.ext
    exact Prod.ext rfl (congrArg (fun j => f (x.val j)) (add_assoc k i 1).symm)

theorem lift_reads : (lift G f).Reads 0 1 := by
  intro x y w
  exact Subtype.ext (Prod.ext w.zero (congrArg f (w 1 (by omega) (by omega))))

theorem project_reads : (lift G f).inv.Reads 0 0 :=
  fun _ _ w => congrArg (fun p : (split G f).V => p.val.1) w.zero

end WilliamsSSE.Paper.Conjugacy
end
