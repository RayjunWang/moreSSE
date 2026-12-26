import Paper.JourneySelected

/-! # Reconstructing products and sums of costs -/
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

variable {F : ∀ x, Board (m x)} {N : X → ℕ}
  {R S : ∀ x, ℕ → Board (m x)}

theorem fwd_read (a : Qty Γ m) (c : Qty Γ b)
    (p : Named Γ (fun x => keys (m x) (b x)) i)
    (q : Named Γ (fun x => keys (m x) (b x)) j) :
    Entries Γ (fun x => fwd (i x) (j x)) :=
  Entries.ite (p.eq q) .one (a.fields c q).1

theorem rev_read (a : Qty Γ m) (c : Qty Γ b)
    (p : Named Γ (fun x => keys (m x) (b x)) i)
    (q : Named Γ (fun x => keys (m x) (b x)) j) :
    Entries Γ (fun x => rev (i x) (j x)) :=
  Entries.ite (p.eq q) (a.dest c p) (a.fields c q).2

theorem total_cost (p : Qty Γ N) (a : Can Γ m) (t : Can Γ k)
    (u : Matrices Γ k R) (v : Matrices Γ k S) :
    Colors Γ fun x => bill (N x) (R x) (S x) (k x) := by
  unfold bill
  refine Colors.sumRange t ?_
  intro Y Δ f i z e
  exact Colors.cost (u f z e) (v f z e) (a.pull f) (a.pull f) (p.can.pull f) (p.short.pull f)

theorem Pick.north (w : Pick Γ b False F) :
    Matrices Γ w.length (fun x => Journey.north (w.pts x)) := by
  intro Y Δ v i z _
  have p := (w.dim.edges w.width False).pull v
  have t := w.time.pull v
  exact fwd_read (w.dim.pull v) (w.width.pull v)
    (p.position t t (w.first.pull v) (w.last.pull v) z)
    (p.position t t (w.first.pull v) (w.last.pull v) (z.add (.lit 1)))

theorem Pick.south (w : Pick Γ b False F) :
    Matrices Γ w.length (fun x => Journey.south (w.pts x)) := by
  intro Y Δ v i z _
  have p := (w.dim.edges w.width False).pull v
  have t := w.time.pull v
  exact rev_read (w.dim.pull v) (w.width.pull v)
    (p.position t t (w.first.pull v) (w.last.pull v) z)
    (p.position t t (w.first.pull v) (w.last.pull v) (z.add (.lit 1)))

end Journey

end WilliamsSSE.Paper.Machine
end
