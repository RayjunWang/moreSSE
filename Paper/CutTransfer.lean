import Paper.CutSup

/-! # Applying the preliminary delay and transferring labels -/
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

theorem Data.early (a : Data Γ A η) (p : Entries Γ U) :
    Entries Γ (fun x => Prescription.early (A x) (U x)) := by
  have c : Can Γ fun x => Fintype.card (Fin (m x)) :=
    a.order.congr fun _ => (Fintype.card_fin _).symm
  exact (a.table.pow c a.order).mul p a.order

theorem Values.transfer (v : Values Γ g) (a : Data Γ A η) (p : Entries Γ U) :
    Values Γ fun x => Prescription.transfer (A x) (g x) (U x) := by
  intro Y Δ w j t
  let H := fun y => Prescription.early (A (w y)) (U (w y))
  let h := fun y i => if Prescription.absolute (H y) i (j y) ≠ 0 then g (w y) i else 0
  have z : Values Δ h := by
    intro Z Θ r i e
    have f := (a.early p) (w.comp r) e (t.pull r)
    have u : Test Θ fun z => Prescription.absolute (H (r z)) (i z) (j (r z)) ≠ 0 :=
      (f.abs.eq (.lit 0)).not
    exact u.ite (v (w.comp r) e) (.lit 0)
  exact z.sup (a.order.pull w)

end WilliamsSSE.Paper.Machine
end
