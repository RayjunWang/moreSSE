import Paper.TimeCan

/-! # Evaluating procedures on computed inputs -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Fast
open Polynomial
open Machine (Small)
open Machine.Bit
variable {X Y Z : Type} {n f g a b : X → ℕ}
variable {Γ : View X} {Δ : View Y} {Θ : View Z}

structure Query (Δ : View Y) (Γ : View X) where
  atPoint : Y → X
  same : ∀ y, Γ.size (atPoint y) = Δ.size y
  read : Can Δ (fun y => Γ.tag (atPoint y))

instance : CoeFun (Query Δ Γ) (fun _ => Y → X) := ⟨Query.atPoint⟩

theorem _root_.WilliamsSSE.Paper.Machine.Small.fastPull
    (p : Small Γ.size f) (u : Query Δ Γ) : Small Δ.size (fun y => f (u y)) := by
  obtain ⟨r,h⟩ := p
  exact ⟨r,fun y => by rw [← u.same];exact h (u y)⟩

theorem Tiny.pull (p : Tiny Γ.size f) (u : Query Δ Γ) :
    Tiny Δ.size (fun y => f (u y)) := by
  obtain ⟨r,h⟩ := p
  exact ⟨r,fun y => by rw [← u.same];exact h (u y)⟩

theorem Can.pull (p : Can Γ f) (u : Query Δ Γ) : Can Δ (fun y => f (u y)) := by
  have a := p.program.extend u.atPoint ((Safe.empty _).cons Γ.bound)
  rw [show Γ.size ∘ u.atPoint = Δ.size from funext u.same] at a
  exact ⟨u.read.program.compose a⟩

def Query.id (Γ : View X) : Query Γ Γ := ⟨fun x => x,fun _ => rfl,.tag⟩

def Query.comp (u : Query Δ Γ) (v : Query Θ Δ) : Query Θ Γ :=
  ⟨fun z => u (v z),fun z => (u.same _).trans (v.same z),u.read.pull v⟩

def View.sub (Γ : View X) (S : X → Prop) : View {x // S x} :=
  ⟨fun x => Γ.size x,fun x => Γ.tag x,Γ.bound.after Subtype.val⟩

def Query.incl (Γ : View X) (S : X → Prop) : Query (Γ.sub S) Γ :=
  ⟨Subtype.val,fun _ => rfl,.tag⟩

theorem Can.branch {S : X → Prop} (k : Can Γ a) (s : ∀ x, S x ↔ a x=0)
    (h : Can (Γ.sub S) fun x => f x) (g : Can (Γ.sub (fun x => ¬ S x)) fun x => f x) :
    Can Γ f := by
  have e : S = fun x => a x=0 := funext fun x => propext (s x)
  subst S
  refine ⟨k.program.branch ?_ (fun _ => h.program) (fun _ => g.program)⟩
  obtain ⟨p,u⟩ := h.bound
  obtain ⟨q,v⟩ := g.bound
  refine ⟨p+q,fun x => ?_⟩
  rw [eval_add]
  by_cases z : a x=0
  · exact (u ⟨x,z⟩).trans (Nat.pow_le_pow_right (by decide) (Nat.le_add_right ..))
  exact (v ⟨x,z⟩).trans (Nat.pow_le_pow_right (by decide) (Nat.le_add_left ..))

end WilliamsSSE.Paper.Fast
end
