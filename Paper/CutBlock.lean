import Paper.CutRank

/-! # Reading canonical diagonal blocks of natural and signed matrices -/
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

theorem Values.count (v : Values Γ g) (p : Can Γ m) (c : Can Γ l) :
    Can Γ (fun x => Fintype.card (Components.Cell (g x) (l x))) := by
  have t : Can Γ fun x => (univ.filter fun j => g x j=l x).card := by
    refine p.countFin ?_
    intro Y Δ w i e
    exact (v w e).eq (c.pull w)
  exact t.congr fun _ => (Fintype.card_subtype _).symm

theorem Values.order (v : Values Γ g) (p : Can Γ m) (c : Can Γ l) (e : Index Γ i) :
    Can Γ (fun x => cellRank (g x) (l x) (i x)) := by
  unfold cellRank
  refine p.countFin ?_
  intro Y Δ w j t
  exact ((v w t).eq (c.pull w)).and (t.lt (e.pull w))

theorem Values.access (v : Values Γ g) (p : Can Γ m) (c : Can Γ l) :
    PositionsOf Γ (fun x => atNumber (g x) (l x)) := by
  intro Y Δ w k e
  refine (p.pull w).findFin ?_
  intro Z Θ z j t
  have d := (v (w.comp z) t).eq (c.pull (w.comp z))
  have y := (v.pull (w.comp z)).order (p.pull (w.comp z)) (c.pull (w.comp z)) t
  exact (d.and (y.eq (e.pull z).can)).congr fun _ => (atNumber_eq _ _ _ _).symm

theorem Data.block (a : Data Γ A η) (v : Values Γ g) (c : Can Γ l) :
    Data Γ (fun x => (block (g x) (l x) (l x) (A x)).submatrix
      (numbering (g x) (l x)) (numbering (g x) (l x))) η := by
  have t := v.access a.order c
  refine ⟨v.count a.order c,a.dim.mono ?_,a.bits,a.width,a.table.submatrix t t,?_⟩
  · exact fun _ => (Fintype.card_subtype_le _).trans_eq (Fintype.card_fin _)
  · exact fun x _ _ => a.bound x _ _

theorem Entries.part (p : Entries Γ U) (a : Can Γ m) (b : Can Γ n) (c : Can Γ l)
    (v : Values Γ g) (t : Values Γ h) :
    Entries Γ (fun x => (part (g x) (h x) (l x) (U x)).submatrix
      (numbering (g x) (l x)) (numbering (h x) (l x))) :=
  p.submatrix (v.access a c) (t.access b c)

end WilliamsSSE.Paper.Machine
end
