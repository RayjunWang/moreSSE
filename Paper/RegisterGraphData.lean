import Paper.RegisterNodes
import Paper.AddressScratch

/-! # Polynomial-space access to the graph data -/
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

structure GraphData (Γ : View X) (s n N d : X → ℕ) (w : ∀ x, Option (Fin (s x)) → ℤ) : Prop where
  order : Can Γ s
  size : Can Γ n
  dim : Short Γ s
  rank : Short Γ n
  radius : Can Γ N
  scale : Can Γ d
  weights : ∀ ⦃Y : Type⦄ ⦃Δ : View Y⦄ (q : Query Δ Γ) {i : ∀ y, Option (Fin (s (q y)))},
    Named Δ (fun y => Numbers.option (s (q y))) i → Signed Δ fun y => Address.reduce (d (q y)) (w (q y)) (i y)

namespace GraphData

theorem pull (p : GraphData Γ s n N d w) (z : Query Δ Γ) :
    GraphData Δ (fun y => s (z y)) (fun y => n (z y)) (fun y => N (z y)) (fun y => d (z y))
      (fun y => w (z y)) := by
  refine ⟨p.order.pull z,p.size.pull z,p.dim.pull z,p.rank.pull z,p.radius.pull z,
    p.scale.pull z,?_⟩
  intro Z Θ y i a
  exact p.weights (z.comp y) a

theorem labels (p : GraphData Γ s n N d w) :
    Can Γ (fun x => Address.labels (n x) (N x)) := p.radius.labelCount p.size p.rank

theorem vertices (p : GraphData Γ s n N d w) :
    Can Γ (fun x => Address.vertices (s x) (n x) (N x)) :=
  p.radius.nodeCount p.size p.rank p.order p.dim

theorem mat (p : GraphData Γ s n N d w) (c : Index Γ a₀) :
    Entries Γ (fun x => matrix (a₀ x)) := c.matrix p.radius p.size p.rank

theorem part (p : GraphData Γ s n N d w) (a : Index Γ u) {i : ∀ x, Option (Fin (s x))}
    (t : Named Γ (fun x => Numbers.option (s x)) i) :
    Entries Γ (fun x => tuple (u x) (i x)) :=
  a.tuple t p.radius p.size p.rank p.order p.dim

theorem value (p : GraphData Γ s n N d w) (a : Index Γ u) :
    Entries Γ (fun x => Local.value (Address.reduce (d x) (w x)) (tuple (u x))) := by
  unfold Local.value
  apply Entries.sumNames (A:=fun x => Numbers.option (s x)) (p.order.add (.lit 1))
  intro Y Δ z i t
  exact ((p.pull z).part (a.pull z) t).smul (p.weights z t)

theorem law (p : GraphData Γ s n N d w) (a : Index Γ u) (b : Index Γ v) (c : Index Γ a₀) :
    Test Γ (fun x => ∀ i, tuple (u x) i * matrix (a₀ x) = matrix (a₀ x) * tuple (v x) i) := by
  apply Can.allNames (A:=fun x => Numbers.option (s x)) (p.order.add (.lit 1))
  intro Y Δ z i t
  have g := p.pull z
  have l := (p.mat c).pull z
  exact (((g.part (a.pull z) t).mul l g.size).test
    (l.mul (g.part (b.pull z) t) g.size) g.size g.size)
end GraphData

end WilliamsSSE.Paper.Machine
end
