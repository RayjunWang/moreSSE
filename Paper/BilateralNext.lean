import Paper.BilateralLift
import Paper.BilateralCodes

/-!
# One extra input symbol supplied by an out-split
-/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Conjugacy
open scoped Classical
variable {G H K : Graph} {m n a b : ℕ}

theorem window_project {x y : (split G id).X} (w : Window m n x y) :
    Window m (n+1) (project G id x) (project G id y) := by
  intro k l r
  by_cases e : k ≤ n
  · exact congrArg (fun p : (split G id).V => p.val.1) (w k l e)
  · rw [show k = (n:ℤ)+1 by omega]
    exact (x.property n).2.trans ((congrArg (fun p : (split G id).V => p.val.2)
      (w n (by omega) le_rfl)).trans (y.property n).2.symm)

theorem drop_forward {C : Code G H} (h : C.Reads m n) (p : ∃ a b, C.inv.Reads a b) :
    ∃ (J : Graph) (D : Code J H), Williams.Subdivision.SSE G.M J.M ∧
      D.Reads m 0 ∧ ∃ a b, D.inv.Reads a b := by
  induction n generalizing G with
  | zero => exact ⟨G,C,.same _,h,p⟩
  | succ n ih =>
    let D := (lift G id).inv.comp C
    have u : D.Reads m n := fun _ _ w => h _ _ (window_project w)
    obtain ⟨a,b,t⟩ := p
    have v : D.inv.Reads (a+0) (b+1) := t.compose (lift_reads G id)
    obtain ⟨J,E,r,s,q⟩ := ih u ⟨_,_,v⟩
    exact ⟨J,E,(split_step G id).join r,s,q⟩

end WilliamsSSE.Paper.Conjugacy
end
