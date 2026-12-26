import Paper.CountSpan

/-! # Computing the periodic subgroup test -/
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
open Finset WilliamsSSE.Periods
variable {N d : X → ℕ} {F : ∀ x, SG.Vector (N x)}

theorem Data.toggles {t : ∀ x, Fin (N x) → Fin 2} (a : Data Γ A η)
    (p : Can Γ N) (r : Short Γ N) (v : PositionsOf Γ t) :
    Colors Γ fun x => Machine.toggles (A x) (t x) := by
  unfold Machine.toggles
  refine Colors.sumFin p ?_
  intro Y Δ w i z
  have e := (a.pull w).census ((r.pull w).mono fun _ => (Fin.isLt _).le) z.can
  have h := p.pull w
  have s := z.can.add (.lit 1)
  exact Colors.ite ((v w z).eq Index.zero) Colors.zero
    (Colors.ite (s.lt e) (Colors.sign h (r.pull w) s) Colors.zero)

theorem Data.member (a : Data Γ A η) (p : Can Γ N) (r : Short Γ N) (v : Colors Γ F) :
    Test Γ fun x => F x ∈ SG.group (A x) (N x) := by
  refine Test.congr ?_ (fun x => (group_test (A x) (F x)).symm)
  refine p.existsMaps r (.lit 2) ?_
  intro Y Δ w t z
  have u := (a.pull w).toggles (p.pull w) (r.pull w) z
  unfold Explains
  refine (p.pull w).allFin ?_
  intro Z Θ y i e
  have h := (a.pull (w.comp y)).census ((r.pull (w.comp y)).mono fun _ => (Fin.isLt _).le) e.can
  exact h.zero.imp (((v (w.comp y) e).eq (u y e)).congr fun _ => Fin.ext_iff.symm)

end WilliamsSSE.Paper.Machine
end
