import Paper.RegisterLex

/-! # Comparing all cyclic rotations, including equality of initial segments -/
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
variable {R R' : ∀ x, Fin (d x) → Token (m x) (n x)}
  {Q Q' : ∀ x, Fin (d x) → Token (n x) (m x)}

def Sequence (Γ : View X) {m n d : X → ℕ} (f : ∀ x, Fin (d x) → Token (m x) (n x)) :=
  ∀ ⦃Y : Type⦄ ⦃Δ : View Y⦄ (v : Query Δ Γ) {i : ∀ y, Fin (d (v y))},
    Index Δ i → TokenRead Δ (fun y => f (v y) (i y))

namespace Sequence
theorem pull (p : Sequence Γ R) (v : Query Δ Γ) : Sequence Δ (fun y => R (v y)) := by
  intro Z Θ w i a
  exact p (v.comp w) a

variable [∀ x, NeZero (d x)]

theorem compare (p : Sequence Γ R) (q : Sequence Γ R') (s : Can Γ d)
    (a : Index Γ i) (b : Index Γ j) :
    Test Γ (fun x => rank (R x) (i x) < rank (R' x) (j x)) := by
  change Test Γ fun x => ∃ k : Fin (d x),
    (∀ l, l<k → R x (l+i x)=R' x (l+j x)) ∧ R x (k+i x)<R' x (k+j x)
  apply s.existsFin
  intro Y Δ v k t
  have c := s.pull v
  have h := p v (t.add (a.pull v) c)
  have g := q v (t.add (b.pull v) c)
  refine Test.and ?_ (h.cmp g).lt
  apply c.allFin
  intro Z Θ w l r
  let u := v.comp w
  have h₀ := p u (r.add (a.pull u) (s.pull u))
  have g₀ := q u (r.add (b.pull u) (s.pull u))
  exact (r.lt (t.pull w)).imp (h₀.cmp g₀).eq

theorem least (p : Sequence Γ R) (s : Can Γ d) (a : Index Γ i) :
    Test Γ (fun x => Least (rank (R x)) (i x)) := by
  unfold Least
  apply s.allFin
  intro Y Δ v k t
  exact (t.eq (a.pull v)).not.imp
    (compare (R:=fun y => R (v y)) (R':=fun y => R (v y))
      (p.pull v) (p.pull v) (s.pull v) (a.pull v) t)

theorem inverts (p : Sequence Γ R) (p' : Sequence Γ R')
    (w : Sequence Γ Q) (w' : Sequence Γ Q') (s : Can Γ d) :
    Test Γ (fun x => Inverts (rank (R x)) (rank (R' x)) (rank (Q x)) (rank (Q' x))) := by
  unfold Inverts
  refine (p.least s .zero).and ((p'.least s .zero).and
    ((p.compare p' s .zero .zero).and ?_))
  apply s.existsFin
  intro Y Δ v i t
  apply (s.pull v).existsFin
  intro Z Θ u j a
  let y := v.comp u
  have b : Sequence Θ (fun z => Q (y z)) := w.pull y
  have c : Sequence Θ (fun z => Q' (y z)) := w'.pull y
  have l := s.pull y
  exact (b.least l (t.pull u)).and ((c.least l a).and
    (c.compare b l a (t.pull u)))

end Sequence

end WilliamsSSE.Paper.Machine
end
