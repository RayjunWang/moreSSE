import Paper.RegisterScalar

/-! # Testing a code and recovering its two integer matrices -/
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

theorem Test.select {P Q R : X → Prop} [DecidablePred P]
    (p : Test Γ P) (q : Test Γ Q) (r : Test Γ R) :
    Test Γ (fun x => if P x then Q x else R x) := by
  refine ((p.and q).or (p.not.and r)).congr fun x => ?_
  by_cases h : P x <;> simp [h]

namespace GraphData

theorem count (p : GraphData Γ s n N d w) :
    Can Γ fun x => (tickets (n x) (N x)).size :=
  (Can.lit 2).mul ((Can.lit 2).mul (p.labels.mul p.labels))

theorem fields (p : GraphData Γ s n N d w)
    (c : Named Γ (fun x => tickets (n x) (N x)) z) :
    Test Γ (fun x => (z x).1=0) ∧ Test Γ (fun x => (z x).2.1=0) ∧
    Index Γ (fun x => (z x).2.2.1) ∧ Index Γ (fun x => (z x).2.2.2) := by
  unfold tickets at c
  dsimp only at c
  have b := p.labels
  obtain ⟨a,e⟩ := c.split ((Can.lit 2).mul (b.mul b))
  obtain ⟨i,j⟩ := e.split (b.mul b)
  obtain ⟨r,t⟩ := j.split b
  exact ⟨a.eq (Can.lit 0),i.eq (Can.lit 0),r,t⟩

theorem check (p : GraphData Γ s n N d w) (a : Index Γ u) (b : Index Γ v)
    (c : Named Γ (fun x => tickets (n x) (N x)) z) :
    Test Γ fun x => Ticket.ok (z x) (w x) (d x) (u x) (v x) := by
  obtain ⟨i,j,l,k⟩ := p.fields c
  have h := j.ite (.lit 1) p.scale
  exact i.select (p.direct a b l k h) (p.direct b a l k h)

theorem both (p : GraphData Γ s n N d w)
    (c : Named Γ (fun x => tickets (n x) (N x)) z) :
    Entries Γ (fun x => Ticket.fwd (z x) (d x)) ∧
    Entries Γ (fun x => Ticket.rev (z x) (d x)) := by
  obtain ⟨i,j,l,k⟩ := p.fields c
  have h := Signed.natural p.scale.read
  have y := (p.mat l).smul h
  have y' := p.mat k
  have t := Entries.ite j (y'.smul h) y'
  exact ⟨Entries.ite i y t,Entries.ite i t y⟩

end GraphData

end WilliamsSSE.Paper.Machine
end
