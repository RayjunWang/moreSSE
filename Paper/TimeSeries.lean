import Paper.TimeClip

/-! # Entry access to modular representatives of truncated polynomials -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Fast
open Polynomial
open Machine (Small)
open Machine.Bit
variable {X Y Z : Type} {n f g a b : X → ℕ}
variable {Γ : View X} {Δ : View Y} {Θ : View Z}
open Williams.Restriction.Truncation Williams.Layer Residues Matrix Finset
variable {m l k : X → ℕ} {u w t : ∀ x, RingAt (n x)} {h : ∀ x, 0 < n x}
  {i : ∀ x, Fin (n x)} {P : X → Prop} {z : X → ℤ}

def stock {N : ℕ} (x : RingAt N) := clip (cap N) (jet N x)

def Series (Γ : View X) {n : X → ℕ} (u : ∀ x, RingAt (n x)) :=
  Entries Γ (fun x => stock (u x))

def Query.restrict (v : Query Δ Γ) (P : X → Prop) :
    Query (Δ.sub fun y => P (v y)) (Γ.sub P) :=
  ⟨fun y => ⟨v y,y.property⟩,fun y => v.same y,
    v.read.pull (Query.incl Δ fun y => P (v y))⟩

namespace Series

theorem raw (p : Series Γ u) : Entries Γ fun x => stock (u x) := p

theorem pull (p : Series Γ u) (v : Query Δ Γ) :
    Series Δ (fun y => u (v y)) := p.raw.pull v

theorem congr (p : Series Γ u) (e : ∀ x, u x = w x) : Series Γ w := funext e ▸ p

theorem of_jet (d : Brief Γ n) (p : Entries Γ fun x => jet (n x) (u x)) :
    Series Γ u := p.clip d.cap

theorem zero : Series Γ fun x => (0 : RingAt (n x)) := by
  exact Entries.zero.congr fun x => by ext i j;simp [stock,clip_apply]

theorem one (d : Brief Γ n) : Series Γ fun x => (1 : RingAt (n x)) := by
  exact of_jet d (Entries.one.congr fun _ => (map_one _).symm)

theorem int (p : Signed Γ z) (d : Brief Γ n) :
    Series Γ fun x => (z x : RingAt (n x)) := by
  apply of_jet d
  intro Y Δ v i j a b
  refine (Signed.choose (a.eq b) (p.pull v) (.lit 0)).congr fun y => ?_
  simp only [map_intCast,Matrix.intCast_apply,Int.cast_id]

theorem nat (p : Can Γ g) (d : Brief Γ n) :
    Series Γ fun x => (g x : RingAt (n x)) :=
  (int (.natural p) d).congr fun _ => by simp

theorem timeVar (d : Brief Γ n) : Series Γ fun x => tau (n x) := by
  apply of_jet d
  intro Y Δ v i j a b
  exact (Signed.choose (a.can.eq (b.can.add (.lit 1))) (.lit 1) (.lit 0)).congr fun _ =>
    by simp only [jet_tau,lower_apply]

theorem choose (s : Test Γ P) [DecidablePred P] (p : Series Γ u) (q : Series Γ w) :
    Series Γ fun x => if P x then u x else w x := by
  intro Y Δ v i j a b
  refine (Signed.choose (s.pull v) (p.raw v a b) (q.raw v a b)).congr fun y => ?_
  dsimp only
  split <;> rfl

theorem branch (s : Test Γ P) (p : Series (Γ.sub P) fun y => u y)
    (q : Series (Γ.sub fun y => ¬P y) fun y => u y) : Series Γ u := by
  intro Y Δ v i j a b
  refine Signed.branch (s.pull v) ?_ ?_
  · exact p.raw (v.restrict P) (a.pull (Query.incl _ _)) (b.pull (Query.incl _ _))
  · exact q.raw (v.restrict (fun y => ¬ P y)) (a.pull (Query.incl _ _)) (b.pull (Query.incl _ _))

theorem add (p : Series Γ u) (q : Series Γ w) (d : Brief Γ n) :
    Series Γ fun x => u x+w x := by
  exact ((p.raw.add q.raw).clip d.cap).congr fun x => by unfold stock;rw [clip_add,map_add]

theorem sub (p : Series Γ u) (q : Series Γ w) (d : Brief Γ n) :
    Series Γ fun x => u x-w x := by
  exact ((p.raw.sub q.raw).clip d.cap).congr fun x => by unfold stock;rw [clip_sub,map_sub]

theorem neg (p : Series Γ u) (d : Brief Γ n) :
    Series Γ fun x => -u x := (zero.sub p d).congr fun _ => zero_sub _

theorem mul (p : Series Γ u) (q : Series Γ w) (d : Brief Γ n) :
    Series Γ fun x => u x*w x := by
  exact ((p.raw.mul q.raw d).clip d.cap).congr fun x => by unfold stock;rw [clip_mul,map_mul]

theorem head (p : Series Γ u) (b : Index Γ i) (h : ∀ x, 0 < n x) :
    Can Γ fun x => residue (h x) (u x) (i x) := by
  have e : Index Γ (n:=n) fun x => ⟨0,h x⟩ := Can.lit 0
  exact (p.raw.get b e).pos

end Series

end WilliamsSSE.Paper.Fast
end
