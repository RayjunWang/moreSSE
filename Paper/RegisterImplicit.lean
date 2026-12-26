import Paper.RegisterEdgeCheck

/-! # Reachability and a uniform choice of witnesses for local edges -/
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
variable {z : ∀ x, Ticket (n x) (N x)}

def localStep {s : ℕ} (w : Option (Fin s) → ℤ) (d n N : ℕ) :=
  Search.edges (Address.graph w d n N)

namespace GraphData
theorem edges (p : GraphData Γ s n N d w) :
    Edges Γ (fun x => Numbers.fin (Address.vertices (s x) (n x) (N x)))
      (fun x => localStep (w x) (d x) (n x) (N x)) := by
  intro Y Δ y i j b c
  let g := p.pull y
  refine (Can.existsNames (A:=fun z => tickets (n (y z)) (N (y z)))
    (S:=fun z a => Ticket.ok a (w (y z)) (d (y z)) (i z) (j z)) g.count ?_).congr
    fun _ => Ticket.linked.symm
  intro Z Θ v k h
  exact (g.pull v).check (b.pull v) (c.pull v) h

theorem chosen (p : GraphData Γ s n N d w) (a : Index Γ u) (b : Index Γ v) :
    Named Γ (fun x => tickets (n x) (N x))
      (fun x => Ticket.chosen (w x) (d x) (u x) (v x)) := by
  unfold Ticket.chosen
  apply Named.select p.count
  · exact Can.lit 0
  intro Y Δ y i t
  exact (p.pull y).check (a.pull y) (b.pull y) t

theorem path (p : GraphData Γ s n N d w) (a : Index Γ u) (b : Index Γ v) :
    Test Γ fun x => Relation.ReflTransGen (localStep (w x) (d x) (n x) (N x)) (u x) (v x) :=
  p.edges.reachable p.vertices a b

end GraphData

end WilliamsSSE.Paper.Machine
end
