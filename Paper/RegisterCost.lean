import Paper.RegisterPattern

/-! # Computing the signed cost of an arbitrary rectangular edge -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Machine
open Polynomial
variable {X Y Z : Type} {n f g a b : X → ℕ}
variable {Γ : View X} {Δ : View Y} {Θ : View Z}
open Finset
variable {r m k d : X → ℕ} {I J : X → Type}
variable {N : X → ℕ} {F H : ∀ x, SG.Vector (N x)} {S : X → Prop}
open Williams.StationaryTriangles WilliamsSSE.LocalTest Counting
variable {P : ∀ x, Rect (m x) (n x)} {Q : ∀ x, Rect (n x) (m x)}

theorem Colors.period [∀ x, NeZero (d x)] (h : Entries Γ P) (k : Entries Γ Q)
    (s : Can Γ m) (t : Can Γ n) (p : Can Γ N) (r : Short Γ N) (c : Can Γ d) (l : Short Γ d) :
    Colors Γ fun x => ∑ z, contribution (N x) (P x) (Q x) (d x) z := by
  apply Colors.names (A:=fun x => codes (N x) (m x) (n x) (d x))
    ((s.records t p r).power (c.add c) (l.add l))
  intro Y Δ v z b
  exact b.contribution (s.pull v) (t.pull v) (p.pull v) (r.pull v)
    (c.pull v) (l.pull v) (h.pull v) (k.pull v)

theorem Colors.cost (h : Entries Γ P) (k : Entries Γ Q)
    (s : Can Γ m) (t : Can Γ n) (p : Can Γ N) (r : Short Γ N) :
    Colors Γ (fun x => (SG.rule (N x)).cost (P x) (Q x)) := by
  simp_rw [Counting.evaluation]
  apply Colors.sumFin p
  intro Y Δ v i a
  exact Colors.period (h.pull v) (k.pull v) (s.pull v) (t.pull v)
    (p.pull v) (r.pull v) (a.can.add (.lit 1)) ((r.pull v).mono fun y => (i y).isLt)

open Stairs
variable {T U : ∀ x, Board (n x)} {l : X → ℕ}

theorem Colors.bill (p : Entries Γ T) (q : Entries Γ U)
    (r : Can Γ n) (v : Short Γ n) (a : Can Γ l)
    (j : Can Γ fun x => (T x).det.natAbs) (u : ∀ x, (T x).det≠0)
    (c : Can Γ N) (b : Short Γ N) :
    Colors Γ fun x => Stairs.bill (SG.rule (N x)) (T x)
      (Machine.ladder (T x) (U x) (l x)) (l x) := by
  unfold Stairs.bill
  apply Colors.sumRange a
  intro Y Δ w i t _
  obtain ⟨y,z⟩ := (p.pull w).rectangles (q.pull w) (r.pull w) (v.pull w)
    t (a.pull w) (j.pull w) (fun y => u (w y))
  exact Colors.cost y z (r.pull w) (r.pull w) (c.pull w) (b.pull w)

end WilliamsSSE.Paper.Machine
end
