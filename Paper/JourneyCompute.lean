import Paper.JourneyRead

/-! # A checked bit procedure for the route and its two costs -/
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

theorem Pick.trip (w : Pick Γ b False F) (c : Qty Γ N) :
    ∃ P : ∀ x, Pivot.Z (m x) (w.order x), ∃ Q : ∀ x, Pivot.Z (w.order x) (m x),
    ∃ a d : ∀ x, SG.Vector (N x), Entries Γ P ∧ Entries Γ Q ∧ Colors Γ a ∧ Colors Γ d ∧
      ∀ x, Trip (F x) (w.matrix x) (P x) (Q x) (a x) (d x) (w.length x+1) := by
  have e := embed_reads (Γ:=Γ) w.fits
  have h := w.read.mul (transposed e) w.size.can
  have p : Entries Γ (fun x => forward (w.pts x) (w.length x)) :=
    Matrices.product w.time w.dim.can w.north
  have q : Entries Γ (fun x => reverse (w.pts x) (w.length x)) :=
    transposed (Matrices.product (u:=fun x j => (Journey.south (w.pts x) j)ᵀ) w.time w.dim.can
      (fun _ _ v _ i t => transposed (w.south v i t)))
  have hi := Colors.cost e h w.dim.can w.size.can c.can c.short
  have lo := Colors.cost h e w.size.can w.dim.can c.can c.short
  have a := total_cost c w.dim.can w.time w.north w.south
  have d := total_cost c w.dim.can w.time w.south w.north
  exact ⟨_,_,_,_,p.mul e w.dim.can,h.mul q w.dim.can,a.add hi,lo.add d,
    fun x => (w.line x _).join (Trip.crop _ _)⟩

end Journey

end WilliamsSSE.Paper.Machine
end
