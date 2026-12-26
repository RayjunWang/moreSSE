import Paper.TimeBranch

/-! # A deadline for a loop with a polynomial number of iterations -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Fast
open Polynomial
open Machine (Small)
open Machine.Bit
variable {X Y Z : Type} {n f g a b : X → ℕ}
variable {s t r : List (X → ℕ)} {c d : X → ℕ} {m : ℕ}

theorem Tick.iterate {a : ℕ → List ℕ} {i d : ℕ} {p : Cmd}
    (guard : ∀ j, j<d → Machine.Bit.get (a j) 0≠0)
    (done : Machine.Bit.get (a d) 0=0)
    (step : ∀ j, j<d → Tick i p (a j) (a (j+1))) :
    Tick ((i+1)*d+1) (.loop 0 .nonempty p) (a 0) (a d) := by
  induction d generalizing a with
  | zero =>
    rw [Nat.mul_zero]
    exact .done (by simp [Peek.eval,done])
  | succ d ih =>
    have tail := ih (a:=fun j => a (j+1)) (fun j h => guard _ (by omega)) done
      (fun j h => step _ (by omega))
    refine .mono (.again (k:=0) (e:=.nonempty) ?_ (step 0 (by omega)) tail) ?_
    · exact decide_eq_true (guard _ (by omega))
    rw [Nat.mul_succ]
    omega

theorem Work.loop (v : Tiny n d) {u w : List (Stage d → ℕ)}
    (h : Work (n ∘ base) u w) (a : X → ℕ → List ℕ)
    (e₀ : ∀ x, a x 0=atX s x) (e₁ : ∀ x, a x (d x)=atX t x)
    (done : ∀ x, Machine.Bit.get (atX t x) 0=0)
    (guard : ∀ y, Machine.Bit.get (atX u y) 0≠0)
    (before : ∀ y, atX u y=a y.1 y.2.val)
    (after : ∀ y, atX w y=a y.1 (y.2.val+1)) : Work n s t := by
  obtain ⟨p,b,⟨P,r⟩,q⟩ := h
  have pv : Tiny n (fun x => P.eval (n x)) := ⟨P,fun _ => le_rfl⟩
  refine ⟨.loop 0 .nonempty p,_,((pv.add (.const 1)).mul v).add (.const 1),fun x => ?_⟩
  rw [← e₀,← e₁]
  refine Tick.iterate (fun i hi => ?_) (by rw [e₁];exact done x) (fun i hi => ?_)
  · let y : Stage d := ⟨x,⟨i,hi⟩⟩
    simpa only [before] using guard y
  let y : Stage d := ⟨x,⟨i,hi⟩⟩
  simpa only [before,after,Function.comp_apply,base,y] using (q y).mono (r y)

end WilliamsSSE.Paper.Fast
end
