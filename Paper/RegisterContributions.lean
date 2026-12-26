import Paper.RegisterTrack

/-! # Evaluating a pair of periodic tracks -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Machine
open Polynomial
variable {X Y Z : Type} {n f g a b : X → ℕ}
variable {Γ : View X} {Δ : View Y} {Θ : View Z}
open Finset
variable {r m k d : X → ℕ} {I J : X → Type}
variable {N : X → ℕ} {F H : ∀ x, SG.Vector (N x)} {S : X → Prop}
open Orders Patterns
variable {i j : ∀ x, Fin (d x)}
variable {P : ∀ x, WilliamsSSE.Signed.Mat (m x) (n x)} {Q : ∀ x, WilliamsSSE.Signed.Mat (n x) (m x)}
variable {e e' : ∀ x, Edge (P x) (Q x)} {t u : ∀ x, Track (d x) (P x) (Q x)}

variable [∀ x, NeZero (d x)]
namespace TrackKnown

theorem motion (p : TrackKnown Γ t) (s : Can Γ d) :
    Colors Γ (fun x => Orders.motion (fun j => SG.rotation (N x) (d x) (-j))
      (rank (Orders.front (t x))) (rank (Orders.back (t x)))) := by
  classical
  unfold Orders.motion
  apply Colors.sumFin s
  intro Y Δ v j h
  have a := p.pull v
  have b := s.pull v
  exact Colors.ite ((a.fst.least b .zero).and ((a.snd b).least b h))
    (Colors.rotation b (h.minus b)) .zero

theorem charge (p : TrackKnown Γ t) (s : Can Γ d) :
    Colors Γ (fun x => Orders.charge (fun j => SG.rotation (N x) (d x) (-j)) (t x)) := by
  classical
  exact Colors.ite (p.closed s) (p.motion s) .zero

theorem parity (p : TrackKnown Γ t) (q : TrackKnown Γ u)
    (s : Can Γ d) (c : Can Γ N) (b : Short Γ N) :
    Colors Γ (fun x => Orders.parity (SG.sign (N x) (d x)) (t x) (u x)) := by
  classical
  exact Colors.ite ((p.closed s).and ((q.closed s).and
    (p.fst.inverts q.fst (p.snd s) (q.snd s) s))) (Colors.sign c b s) .zero

theorem combine (p : TrackKnown Γ t) (q : TrackKnown Γ u)
    (s : Can Γ d) (c : Can Γ N) (b : Short Γ N) :
    Colors Γ (fun x => Periods.combine (SG.rotation (N x) (d x))
      (SG.sign (N x) (d x)) (t x) (u x)) := by
  classical
  exact (Colors.ite (p.eq q s) (p.charge s) .zero).add (p.parity q s c b)

end TrackKnown

end WilliamsSSE.Paper.Machine
end
