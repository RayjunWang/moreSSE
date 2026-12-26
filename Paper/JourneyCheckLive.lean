import Paper.JourneyLive

/-! # Recognizing recurrent nonnegative endpoints -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Machine
open Polynomial
variable {X Y Z : Type} {n f g a b : X → ℕ}
variable {Γ : View X} {Δ : View Y} {Θ : View Z}
open Matrix Williams Williams.PositiveDelay
namespace Journey
variable {m d r k l u v b c h : X → ℕ}
  {A : ∀ x, Matrix (Fin (m x)) (Fin (m x)) ℕ}
  {i j : ∀ x, Point (m x) (b x)}

variable {F : ∀ x, Board (m x)}

theorem returns (a : Qty Γ m) (f : Entries Γ F) (h : ∀ x, Good (F x)) :
    Test Γ fun x => Components.Recurrent (natural (F x)) := by
  have z : Test Γ fun x => ∀ i, ∃ l < m x+1, 0 < l ∧ 0 < (F x ^ l) i i := by
    refine a.can.allFin ?_
    intro Y Δ v i e
    refine ((a.can.pull v).add (.lit 1)).some_lt ?_
    intro Z Θ w l u _
    have g := (f.pull (v.comp w)).pow u (a.can.pull (v.comp w))
    exact ((Can.lit 0).lt u).and ((Signed.lit 0).lt (g.get (e.pull w) (e.pull w)))
  refine z.congr fun x => ?_
  rw [← recurrent_int,ints_nat (h x)]
  refine ⟨fun p i => ?_,fun p i => ?_⟩
  · obtain ⟨l,_,y,t⟩ := p i
    exact ⟨l,y,t⟩
  obtain ⟨l,y,t,v⟩ := RatioSign.cycle (h x) p i
  rw [Fintype.card_fin] at t
  exact ⟨l,Nat.lt_succ_of_le t,y,v⟩

theorem check_live : Checkable Live := by
  intro X Γ m F a h
  let P := fun x => Good (F x)
  let v := Query.incl Γ P
  exact (good a.can a.can h).guard
    (Q:=fun x => Components.Recurrent (natural (F x)))
    (returns (a.pull v) (h.pull v) fun x => x.property)

theorem Qty.height (a : Qty Γ m) (q : Qty Γ c) :
    Qty Γ fun x => Prescription.height (m x) (c x) :=
  ((((a.add q).add (.lit 2)).mul a).add (a.add q)).add (.lit 1)

end Journey

end WilliamsSSE.Paper.Machine
end
