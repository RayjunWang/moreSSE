import Paper.JourneyImage

/-! # Both the value and the computation of a polynomial parameter -/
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

structure Qty (Γ : View X) (u : X → ℕ) : Prop where
  can : Can Γ u
  short : Short Γ u

theorem Qty.pull (p : Qty Γ u) (w : Query Δ Γ) :
    Qty Δ (fun y => u (w y)) := ⟨p.can.pull w,p.short.pull w⟩

theorem Qty.lit (n : ℕ) : Qty Γ (fun _ => n) := ⟨.lit n,.const n⟩

theorem Qty.add (p : Qty Γ u) (q : Qty Γ v) :
    Qty Γ (fun x => u x+v x) := ⟨p.can.add q.can,p.short.add q.short⟩

theorem Qty.mul (p : Qty Γ u) (q : Qty Γ v) :
    Qty Γ (fun x => u x*v x) := ⟨p.can.mul q.can,p.short.mul q.short⟩

theorem Qty.power (p : Qty Γ u) : Can Γ (fun x => 2^u x) :=
  (Can.lit 2).power p.can p.short

theorem Qty.radius (p : Qty Γ m) (q : Qty Γ c) :
    Qty Γ (fun x => Journey.radius (m x) (c x)) := by
  have t := (p.add q).mul p
  have b := p.add (t.add t)
  have s := p.add (p.add ((p.add b).mul p))
  exact p.add (s.add (p.add (q.add b)))

theorem Qty.labels (p : Qty Γ m) (q : Qty Γ b) :
    Can Γ (fun x => Address.labels (m x) (2^b x)) :=
  q.power.labelCount p.can p.short

theorem Qty.size (p : Qty Γ m) (q : Qty Γ b) :
    Can Γ (fun x => (keys (m x) (b x)).size) :=
  (p.labels q).mul (p.labels q)

end Journey

end WilliamsSSE.Paper.Machine
end
