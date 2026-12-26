import Paper.CutPred

/-! # Accessing the class numbering and the common return matrices -/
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

theorem Data.levelNo (a : Data Γ A η) : Values Γ fun x => PositiveDelay.levelNo (A x) := by
  intro Y Δ v i t
  have h : Can Δ fun y => (predecessors (ints (A (v y))) (i y)).card := by
    unfold predecessors
    refine (a.order.pull v).countFin ?_
    intro Z Θ w j e
    exact ((a.pull (v.comp w)).pred e (t.pull w)).congr fun x =>
      mem_filter.trans (and_iff_right (mem_univ (j x)))
  have u : Can Δ fun y => vertexNo (representative (A (v y)) (i y)) := by
    unfold vertexNo
    refine (a.order.pull v).countFin ?_
    intro Z Θ w j e
    exact e.lt (((a.pull v).rep t).pull w)
  have c : Can Δ fun y => Fintype.card (Fin (m (v y))) :=
    (a.order.pull v).congr fun _ => (Fintype.card_fin _).symm
  exact (h.mul (c.add (.lit 1))).add u

theorem Data.power (a : Data Γ A η) (p : Can Γ k) (d : Can Γ l) (s : Short Γ l)
    (e : ∀ x, m x ≤ l x) (r : ∀ x, k x ≤ l x) :
    Data Γ (fun x => A x ^ k x) (fun x => Prescription.powerHeight (l x) (η x)) := by
  refine ⟨a.order,a.dim,(d.add a.bits).mul d,(s.add a.width).mul s,?_,?_⟩
  · exact (a.table.pow p a.order).congr fun _ => (ints_pow _ _).symm
  exact fun x => Prescription.cap_power (a.bound x)
    (by simpa only [Fintype.card_fin] using e x) (r x)

end WilliamsSSE.Paper.Machine
end
