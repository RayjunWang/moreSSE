import Paper.RegisterVia

/-! # Reading numerator matrices of either rooted path label -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Machine
open Polynomial
variable {X Y Z : Type} {n f g a b : X → ℕ}
variable {Γ : View X} {Δ : View Y} {Θ : View Z}
open Finset
variable {r m k d : X → ℕ} {I J : X → Type}
open Address (Label Node base vertices labels tuple matrix)
variable {s N δ : X → ℕ} {u v : ∀ x, Node (s x) (n x) (N x)}
  {a₀ b₀ : ∀ x, Label (n x) (N x)} {w : ∀ x, Option (Fin (s x)) → ℤ}

namespace GraphData

theorem atPosition (p : GraphData Γ s n N d w) (a : Index Γ u) (b : Index Γ v)
    (t : Can Γ k) : Index Γ (fun x => via (w x) (d x) (u x) (v x) (k x)) :=
  p.edges.position p.vertices p.vertices a b t

theorem adjacent (p : GraphData Γ s n N d w) (a : Index Γ u) (b : Index Γ v) :
    Entries Γ (fun x => east (w x) (d x) (u x) (v x)) ∧
    Entries Γ (fun x => west (w x) (d x) (u x) (v x)) := by
  have e := p.both (p.chosen a b)
  have z : Entries Γ (fun x => (d x:ℤ) • (1:Board (n x))) :=
    Entries.one.smul (.natural p.scale.read)
  exact ⟨Entries.ite (a.eq b) z e.1,Entries.ite (a.eq b) z e.2⟩

theorem steps (p : GraphData Γ s n N d w) (a : Index Γ u) (b : Index Γ v) (t : Can Γ k) :
    Entries Γ (fun x => fStep (w x) (d x) (u x) (v x) (k x)) ∧
    Entries Γ (fun x => bStep (w x) (d x) (u x) (v x) (k x)) :=
  p.adjacent (p.atPosition a b t) (p.atPosition a b (t.add (.lit 1)))

theorem numerators (p : GraphData Γ s n N d w) (a : Index Γ u) (b : Index Γ v) (t : Can Γ k) :
    Entries Γ (fun x => word (fStep (w x) (d x) (u x) (v x)) 0 (k x)) ∧
    Entries Γ (fun x => reverseWord (bStep (w x) (d x) (u x) (v x)) (k x)) := by
  unfold reverseWord
  constructor
  · apply Matrices.product t p.size
    intro Y Δ z i h _
    exact ((p.pull z).steps (a.pull z) (b.pull z) h).1
  · apply Matrices.product t p.size
    intro Y Δ z i h _
    exact ((p.pull z).steps (a.pull z) (b.pull z) (((t.pull z).sub (.lit 1)).sub h)).2

end GraphData

end WilliamsSSE.Paper.Machine
end
