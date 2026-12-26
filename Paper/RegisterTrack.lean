import Paper.RegisterRank

/-! # Uniform access to composable half-edges -/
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

structure EdgeKnown (Γ : View X) {m n : X → ℕ}
    {P : ∀ x, WilliamsSSE.Signed.Mat (m x) (n x)}
    {Q : ∀ x, WilliamsSSE.Signed.Mat (n x) (m x)}
    (e : ∀ x, Edge (P x) (Q x)) : Prop where
  src : Index Γ (fun x => (e x).src)
  dst : Index Γ (fun x => (e x).dst)
  mid : Index Γ (fun x => (e x).mid)
  fst : Can Γ fun x => (e x).a
  snd : Can Γ fun x => (e x).b

theorem EdgeKnown.eq (p : EdgeKnown Γ e) (q : EdgeKnown Γ e') :
    Test Γ (fun x => e x=e' x) := by
  refine ((p.src.eq q.src).and ((p.mid.eq q.mid).and ((p.dst.eq q.dst).and
    ((p.fst.eq q.fst).and (p.snd.eq q.snd))))).congr fun x => ?_
  constructor
  · rintro ⟨a,b,c,f,g⟩
    exact Edge.ext a b c f g
  · intro h
    simp [h]

def TrackKnown (Γ : View X) {m n d : X → ℕ}
    {P : ∀ x, WilliamsSSE.Signed.Mat (m x) (n x)}
    {Q : ∀ x, WilliamsSSE.Signed.Mat (n x) (m x)}
    (t : ∀ x, Track (d x) (P x) (Q x)) :=
  ∀ ⦃Y : Type⦄ ⦃Δ : View Y⦄ (v : Query Δ Γ) {i : ∀ y, Fin (d (v y))},
    Index Δ i → EdgeKnown Δ (fun y => t (v y) (i y))

namespace TrackKnown
theorem pull (p : TrackKnown Γ t) (v : Query Δ Γ) :
    TrackKnown Δ (fun y => t (v y)) := by
  intro Z Θ w i h
  exact p (v.comp w) h

theorem eq (p : TrackKnown Γ t) (q : TrackKnown Γ u) (s : Can Γ d) :
    Test Γ (fun x => t x=u x) := by
  simp_rw [funext_iff]
  apply s.allFin
  intro Y Δ v i a
  exact (p v a).eq (q v a)

variable [∀ x, NeZero (d x)]

theorem closed (p : TrackKnown Γ t) (s : Can Γ d) :
    Test Γ (fun x => Closed (t x)) := by
  unfold Closed
  apply s.allFin
  intro Y Δ v i a
  have k := s.pull v
  exact (p v a).dst.eq (p v (a.add (Index.one k) k)).src

omit [∀ x, NeZero (d x)] in
theorem fst (p : TrackKnown Γ t) :
    Sequence Γ (fun x => Orders.front (t x)) := by
  intro Y Δ v i a
  have b := p v a
  exact ⟨_,_,_,_,_,b.src,b.dst,b.mid,b.fst,b.snd,fun _ => rfl⟩

theorem snd (p : TrackKnown Γ t) (s : Can Γ d) :
    Sequence Γ (fun x => Orders.back (t x)) := by
  intro Y Δ v i a
  have b := p v a
  have k := s.pull v
  have c := p v (a.add (Index.one k) k)
  exact ⟨_,_,_,_,_,b.mid,c.mid,b.dst,b.snd,c.fst,fun _ => rfl⟩
end TrackKnown

end WilliamsSSE.Paper.Machine
end
