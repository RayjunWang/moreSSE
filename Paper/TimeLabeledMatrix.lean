import Paper.TimeLabeledSum

/-! # Determinants and Cramer coordinates on labelled sets -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Fast
open Polynomial
open Machine (Small)
open Machine.Bit
variable {X Y Z : Type} {n f g a b : X → ℕ}
variable {Γ : View X} {Δ : View Y} {Θ : View Z}
open Matrix Finset
variable {I J : X → Type}
variable {D : Labels Γ I} {A : ∀ x, Matrix (I x) (I x) ℤ} {u : ∀ x, I x → ℤ}


def Table (D : Labels Γ I) (A : ∀ x, Matrix (I x) (I x) ℤ) : Prop :=
  ∀ ⦃Y : Type⦄ ⦃Δ : View Y⦄ (v : Query Δ Γ) {i j : ∀ y, I (v y)},
    Known (D.pull v) i → Known (D.pull v) j → Signed Δ fun y => A (v y) (i y) (j y)

def Column (D : Labels Γ I) (u : ∀ x, I x → ℤ) : Prop :=
  ∀ ⦃Y : Type⦄ ⦃Δ : View Y⦄ (v : Query Δ Γ) {i : ∀ y, I (v y)},
    Known (D.pull v) i → Signed Δ fun y => u (v y) (i y)

theorem Table.pull (p : Table D A) (v : Query Δ Γ) :
    Table (D.pull v) (fun y => A (v y)) := by
  intro Z Θ w i j r s
  exact p (v.comp w) r s

theorem Column.pull (p : Column D u) (v : Query Δ Γ) :
    Column (D.pull v) (fun y => u (v y)) := by
  intro Z Θ w i r
  exact p (v.comp w) r

theorem Table.det [∀ x, Fintype (I x)] [∀ x, DecidableEq (I x)] (p : Table D A) : Signed Γ fun x => (A x).det := by
  let B x := (A x).submatrix (D.enum x).symm (D.enum x).symm
  have t : Entries Γ B := by
    intro Y Δ v i j r s
    exact p v ((D.pull v).atIndex r) ((D.pull v).atIndex s)
  exact (t.det D.length).congr fun _ => det_submatrix_equiv_self ..

theorem Table.replace [∀ x, DecidableEq (I x)] (p : Table D A) {j : ∀ x, I x} (q : Known D j) (t : Column D u) :
    Table D (fun x => (A x).updateCol (j x) (u x)) := by
  intro Y Δ v i k r s
  refine (Signed.choose (s.eq (q.pull v)) (t v r) (p v r s)).congr (fun y => ?_)
  simp only [updateCol_apply]

theorem Table.cramer [∀ x, Fintype (I x)] [∀ x, DecidableEq (I x)] (p : Table D A) {j : ∀ x, I x} (q : Known D j) (t : Column D u) :
    Signed Γ (fun x => (A x).cramer (u x) (j x)) :=
  (p.replace q t).det.congr fun _ => (cramer_apply ..).symm

end WilliamsSSE.Paper.Fast
end
