import Paper.TimeFold

/-! # Polynomial time on the finite binary device -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Fast
open Polynomial
open Machine (Small)
open Machine.Bit
variable {X Y Z : Type} {n f g a b : X → ℕ}
variable {s t r : List (X → ℕ)} {c d : X → ℕ} {m : ℕ}

/-- There is one device for the entire family. The time is the number
of single binary transitions, up to and including arrival at a halt. -/
def Polytime (n f g : X → ℕ) : Prop :=
  ∃ (R : Type) (_ : Fintype R) (k : ℕ) (M : Device R k) (P : Polynomial ℕ),
    ∀ x, ∃ a : Point R k, Spent M (P.eval (n x)) (M.start (f x)) a ∧
      M.step a=none ∧ a.2 0=g x

theorem Work.compute (h : Work n [f] [g]) : Polytime n f g := by
  obtain ⟨p,b,⟨P,r⟩,w⟩ := h
  refine ⟨↥(Locations p),inferInstance,width p,compile p,P,fun x =>
    ⟨pos p [] [g x],?_,compiled_halt _ _,rfl⟩⟩
  obtain ⟨t,m,e,q⟩ := Tick.execute (x:=f x) (y:=g x) (w x)
  exact ⟨t,m,e.trans (r x),q⟩

theorem Quick.compute (v : Quick n [f] g) (h : Small n f) : Polytime n f g :=
  (v.only h).compute

end WilliamsSSE.Paper.Fast
end
