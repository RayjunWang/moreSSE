import Paper.TimeProblemRun
import Paper.TimeReadable

/-! # Coding a triple even as its finite index sets change -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Fast
open Polynomial
open Machine (Small)
open Machine.Bit
variable {X Y Z : Type} {n f g a b : X → ℕ}
variable {Γ : View X} {Δ : View Y} {Θ : View Z}
open Matrix Finset Williams Williams.PositiveDelay
open Prescription (Stage Width height total)
namespace Reduction
variable {C D : X → Problem} {d r k : X → ℕ}

def Problem.code (C : Problem) :=
  Nat.pair (Fintype.card C.I) (Nat.pair (Fintype.card C.J)
    (Nat.pair (buffer (array (ints C.A))) (Nat.pair (buffer (array (ints C.B)))
      (buffer (array C.U)))))

def Ready (Γ : View X) (C : X → Problem) :=
  Input Γ (fun x => (C x).A) (fun x => (C x).B) (fun x => (C x).U)

namespace Ready

theorem input (p : Ready Γ C) :
    Input Γ (fun x => (C x).A) (fun x => (C x).B) (fun x => (C x).U) := p

theorem pull (p : Ready Γ C) (v : Query Δ Γ) :
    Ready Δ fun y => C (v y) := p.input.pull v

theorem congr (p : Ready Γ C) (e : ∀ x, C x=D x) : Ready Γ D := funext e ▸ p

theorem build (p : Ready Γ C) : Can Γ fun x => (C x).code := by
  have a := p.input.rows.brief
  have b := p.input.cols.brief
  have u := p.input.left.numbered.build a a
  have v := p.input.right.numbered.build b b
  have w := p.input.mat.numbered.build a b
  exact a.can.pair (b.can.pair (u.pair (v.pair w)))

theorem read (p : Can Γ fun x => (C x).code) (d : Short Γ fun x => (C x).dim) : Ready Γ C := by
  unfold Problem.code at p
  have a : Brief Γ fun x => Fintype.card (C x).I :=
    ⟨p.fst,d.mono fun _ => Nat.le_add_right ..⟩
  have b : Brief Γ fun x => Fintype.card (C x).J :=
    ⟨p.snd.fst,d.mono fun _ => Nat.le_add_left ..⟩
  have z := p.snd.snd
  exact ⟨a,b,.ofNumbered (.decode a a z.fst),.ofNumbered (.decode b b z.snd.fst),
    .ofNumbered (.decode a b z.snd.snd)⟩

theorem classes (p : Ready Γ C) : Test Γ fun x => (C x).finish = true := p.input.classes

end Ready

end Reduction

end WilliamsSSE.Paper.Fast
end
