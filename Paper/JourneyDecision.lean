import Paper.JourneyPrice

/-! # Evaluating the comparison without storing either product -/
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
namespace Journey
variable {r s i j t : X → ℕ}
  {H : ∀ x, Board (r x)} {K : ∀ x, Board (s x)}
  {P : ∀ x, Pivot.Z (m x) (r x)} {Q : ∀ x, Pivot.Z (r x) (m x)}
  {R : ∀ x, Pivot.Z (n x) (s x)} {S : ∀ x, Pivot.Z (s x) (n x)}
  {α β γ δ : ∀ x, SG.Vector (Prescription.compareLevel (m x))}

theorem from_trips (a : Data Γ A η) (b : Data Γ B η) (u : Entries Γ U)
    (p : ∀ x, Components.PrimitiveGraph (A x)) (q : ∀ x, Components.PrimitiveGraph (B x))
    (w : ∀ x, Prescription.Admissible (A x) (B x) (U x))
    (v : Qty Γ (fun x => Prescription.compareLevel (m x)))
    (e : ∀ x, PositiveDelay.Signed (ints (A x)) (ints (B x)) (U x) (V x) (l x))
    (d : ∀ x, 0<l x)
    (z : ∀ x, Trip (ints (A x)) (H x) (P x) (Q x) (α x) (β x) (i x))
    (y : ∀ x, Trip (ints (B x)) (K x) (R x) (S x) (γ x) (δ x) (j x))
    (vH : ∀ x, (H x).det≠0) (vK : ∀ x, (K x).det≠0) (f : Qty Γ r)
    (time : Can Γ fun x => i x+l x+j x) (det : Can Γ fun x => (H x).det.natAbs)
    (c : Entries Γ H) (d₁ : Entries Γ Q) (d₂ : Entries Γ R) (x₁ : Colors Γ α) (x₂ : Colors Γ δ) :
    Test Γ fun x => Linear.Lifts (A x) (B x) (U x) := by
  have t : r=s := funext fun x => ranks (z x).pair (y x).pair (e x) (vH x) (vK x)
  subst s
  have M := (d₁.mul u a.order).mul d₂ b.order
  have h := Colors.bill c M f.can f.short time det vH v.can v.short
  exact (a.member v.can v.short ((x₁.add h).add x₂)).congr fun x =>
    (price (p x) (q x) (w x) (z x) (y x) (e x) (vH x) (d x)).symm

theorem lag_bound (a : Can Γ m) (b : Can Γ n) (u : Can Γ t) :
    Can Γ (fun x => PosLag.lag (m x) (n x) (t x)) :=
  b.add ((a.add ((((a.add u).mul a).mul a).mul b)).add (.lit 1))

end Journey

end WilliamsSSE.Paper.Machine
end
