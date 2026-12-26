import Paper.CheckPair

/-! # Reading the sign of an arbitrary filtered candidate -/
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
variable {R : X → Type} [∀ x, PartialOrder (R x)]
  {r : ∀ x, Fin (m x) → R x} {s : ∀ x, Fin (n x) → R x}
variable [∀ x, DecidableEq (R x)]

theorem signs_test (a : Data Γ A η) (b : Data Γ B η) (t : Visible Γ r s) (u : Visible Γ s r)
    (p : Entries Γ U) (w : Entries Γ V)
    (ra : ∀ x, Components.Recurrent (A x)) (rb : ∀ x, Components.Recurrent (B x))
    (c : Can Γ l) (d : Short Γ l) (e : ∀ x, m x ≤ l x) (f : ∀ x, n x ≤ l x)
    (h : ∀ x, Linear.Frame (A x) (r x) (Linear.period (l x)))
    (j : ∀ x, Linear.Frame (B x) (s x) (Linear.period (l x)))
    (z : ∀ x, Linear.Pair (A x) (B x) (r x) (s x) (Linear.period (l x)) (U x) (V x) (k x)) :
    Test Γ (fun x => AllPlus (r x) (s x) (ints (A x)^Linear.period (l x)) (U x)) := by
  have ac := a.table.pow (periodAccess c d) a.order
  have y := w.mul (ac.pow (.lit 2) a.order) a.order
  obtain ⟨g,gc,gw⟩ := (p.magnitude.mul y.magnitude b.order).height a.order a.order
  have v := signDelay c d a.bits a.width gc
  refine (t.positive u a.order b.order ((ac.pow (v.add v) a.order).mul p a.order)).congr fun x => ?_
  exact (RatioSign.cells (good_ints _) (good_ints _)
    ((recurrent_int _).mpr (ra x)) ((recurrent_int _).mpr (rb x))
    (by simpa only [Fintype.card_fin] using e x) (by simpa only [Fintype.card_fin] using f x)
    (a.height x) (b.height x) (h x).onto (j x).onto (h x).fills (j x).fills
    (z x).raised (z x).along (z x).across (gw x)).symm

end WilliamsSSE.Paper.Machine
end
