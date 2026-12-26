import Paper.TimeSignedSum
import Mathlib.Data.Matrix.Mul

/-! # Polynomial-time entry access and matrix multiplication -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Fast
open Polynomial
open Machine (Small)
open Machine.Bit
variable {X Y Z : Type} {n f g a b : X → ℕ}
variable {Γ : View X} {Δ : View Y} {Θ : View Z}

open Finset Matrix
variable {m l : X → ℕ}
  {A B : ∀ x, Matrix (Fin (m x)) (Fin (n x)) ℤ}
  {C : ∀ x, Matrix (Fin (n x)) (Fin (l x)) ℤ}

def Entries (Γ : View X) {m n : X → ℕ} (A : ∀ x, Matrix (Fin (m x)) (Fin (n x)) ℤ) : Prop :=
  ∀ ⦃Y : Type⦄ ⦃Δ : View Y⦄ (v : Query Δ Γ) {i : ∀ y, Fin (m (v y))} {j : ∀ y, Fin (n (v y))},
    Index Δ i → Index Δ j → Signed Δ (fun y => A (v y) (i y) (j y))

namespace Entries

theorem pull (p : Entries Γ A) (v : Query Δ Γ) :
    Entries Δ (fun y => A (v y)) := by
  intro Z Θ w i j a b
  exact p (v.comp w) a b

theorem get (p : Entries Γ A) {i : ∀ x, Fin (m x)} {j : ∀ x, Fin (n x)}
    (r : Index Γ i) (s : Index Γ j) : Signed Γ (fun x => A x (i x) (j x)) :=
  p (Query.id Γ) r s

theorem congr (p : Entries Γ A) (h : ∀ x, A x = B x) : Entries Γ B := funext h ▸ p

theorem add (p : Entries Γ A) (q : Entries Γ B) :
    Entries Γ fun x => A x+B x := by
  intro Y Δ v i j r s
  exact (p v r s).add (q v r s)

theorem sub (p : Entries Γ A) (q : Entries Γ B) :
    Entries Γ fun x => A x-B x := by
  intro Y Δ v i j r s
  exact (p v r s).sub (q v r s)

theorem smul {s : X → ℤ} (p : Entries Γ A) (q : Signed Γ s) :
    Entries Γ fun x => s x • A x := by
  intro Y Δ v i j r t
  exact (q.pull v).mul (p v r t)

theorem zero : Entries Γ fun x => (0 : Matrix (Fin (m x)) (Fin (n x)) ℤ) := by
  intro Y Δ v i j r t
  exact .lit 0

theorem one : Entries Γ fun x => (1 : Matrix (Fin (n x)) (Fin (n x)) ℤ) := by
  intro Y Δ v i j r t
  exact (Signed.choose (r.eq t) (.lit 1) (.lit 0)).congr fun _ => (one_apply ..).symm

theorem mul (p : Entries Γ A) (q : Entries Γ C) (t : Brief Γ n) :
    Entries Γ fun x => A x*C x := by
  intro Y Δ v i j r s
  refine Signed.sumFin (u:=fun y k => A (v y) (i y) k * C (v y) k (j y)) (t.pull v) ?_
  intro Z Θ w k b
  exact (p (v.comp w) (r.pull w) b).mul (q (v.comp w) b (s.pull w))

theorem test (p : Entries Γ A) (q : Entries Γ B) (r : Brief Γ m) (s : Brief Γ n) :
    Test Γ fun x => A x=B x := by
  have h : Test Γ fun x => ∀ i j, A x i j=B x i j := by
    apply r.allFin
    intro Y Δ v i k
    apply (s.pull v).allFin
    intro Z Θ w j l
    exact (p (v.comp w) (k.pull w) l).eq (q (v.comp w) (k.pull w) l)
  exact h.congr fun _ => ⟨Matrix.ext,fun t _ _ => t ▸ rfl⟩

end Entries

end WilliamsSSE.Paper.Fast
end
