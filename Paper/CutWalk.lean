import Paper.CutTransfer

/-! # Bounded walks and the cyclic labels of a communicating class -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Machine
open Polynomial
variable {X Y Z : Type} {n f g a b : X → ℕ}
variable {Γ : View X} {Δ : View Y} {Θ : View Z}
open Matrix Williams Williams.PositiveDelay
variable {m l k q u η : X → ℕ}
  {A : ∀ x, Matrix (Fin (m x)) (Fin (m x)) ℕ}
  {B : ∀ x, Matrix (Fin (n x)) (Fin (n x)) ℕ}
  {U : ∀ x, Matrix (Fin (m x)) (Fin (n x)) ℤ}
  {V : ∀ x, Matrix (Fin (n x)) (Fin (m x)) ℤ}
open Finset
open Williams.Components hiding Allowed Recurrent Phases
variable {i j : ∀ x, Fin (m x)}
  {g : ∀ x, Fin (m x) → ℕ} {h : ∀ x, Fin (n x) → ℕ}

theorem Data.walk (a : Data Γ A η) (e : Index Γ i) (f : Index Γ j) (p : Can Γ k) :
    Test Γ fun x => (A x^k x) (i x) (j x) ≠ 0 :=
  ((Signed.lit 0).lt ((a.table.pow p a.order).get e f)).congr fun _ => walk_int _ _ _ _

theorem Data.length (a : Data Γ A η) (e : Index Γ i) (f : Index Γ j) :
    Can Γ fun x => walkLength (A x) (i x) (j x) := by
  have c : Can Γ fun x => Fintype.card (Fin (m x)) :=
    a.order.congr fun _ => (Fintype.card_fin _).symm
  unfold walkLength lengthChoices
  refine c.maxRange ?_
  intro Y Δ v k p _
  exact (a.pull v).walk (e.pull v) (f.pull v) p

theorem Data.labels (a : Data Γ A η) (e : Index Γ i) (c : Can Γ k) :
    Values Γ fun x => label (A x) (i x) (k x) := by
  intro Y Δ v j t
  exact ((a.pull v).length (e.pull v) t).mod (c.pull v)

theorem Data.follows (a : Data Γ A η) (v : Values Γ g) (c : Can Γ k) :
    Test Γ fun x => followsEdges (A x) (g x) (k x) := by
  unfold followsEdges
  refine a.order.allFin ?_
  intro Y Δ w i r
  refine (a.order.pull w).allFin ?_
  intro Z Θ z j t
  have u : Test Θ fun y => A (w (z y)) (i (z y)) (j y) ≠ 0 :=
    ((a.table (w.comp z) (r.pull z) t).eq (.lit 0)).not.congr fun _ => not_congr (Nat.cast_eq_zero (R:=ℤ))
  exact u.imp ((v (w.comp z) t).eq
    (((v (w.comp z) (r.pull z)).add (.lit 1)).mod (c.pull (w.comp z))))

attribute [local instance] PositiveDelay.edgesDec

theorem Data.period (a : Data Γ A η) (e : Index Γ i) :
    Can Γ fun x => PositiveDelay.period (A x) (i x) := by
  have c : Can Γ fun x => Fintype.card (Fin (m x)) :=
    a.order.congr fun _ => (Fintype.card_fin _).symm
  unfold PositiveDelay.period candidates
  refine (c.add (.lit 1)).maxRange ?_
  intro Y Δ v k p _
  have q := (a.pull v).labels (e.pull v) p
  exact ((Can.lit 0).lt p).and (((q.get (e.pull v)).zero).and ((a.pull v).follows q p))

end WilliamsSSE.Paper.Machine
end
