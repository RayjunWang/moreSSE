import Paper.TimePivot
import Paper.AlgorithmStationary

/-! # The exponents and bit budgets of the nonnegative lag test -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Fast
open Polynomial
open Machine (Small)
open Machine.Bit
variable {X Y Z : Type} {n f g a b : X → ℕ}
variable {Γ : View X} {Δ : View Y} {Θ : View Z}
open Matrix Williams.PositiveDelay
variable {m l t r : X → ℕ} {A : ∀ x, Matrix (Fin (m x)) (Fin (m x)) ℕ}
  {B : ∀ x, Matrix (Fin (n x)) (Fin (n x)) ℕ}
  {R : ∀ x, Pivot.Z (m x) (n x)} {V : ∀ x, Pivot.Z (n x) (m x)}

theorem Brief.right {m n t : X → ℕ} (p : Brief Γ m) (q : Brief Γ n) (r : Brief Γ t) :
    Brief Γ (fun x => PosLag.right (m x) (n x) (t x)) :=
  (p.add ((((p.add r).mul p).mul p).mul q)).add (.lit 1)

theorem Brief.lag {m n t : X → ℕ} (p : Brief Γ m) (q : Brief Γ n) (r : Brief Γ t) :
    Brief Γ (fun x => PosLag.lag (m x) (n x) (t x)) :=
  q.add (p.right q r)

theorem Brief.frontBits {n b r : X → ℕ} (p : Brief Γ n) (q : Brief Γ b) (w : Brief Γ r) :
    Brief Γ (fun x => PosLag.frontBits (n x) (b x) (r x)) :=
  p.add (w.add ((p.add q).mul p))

theorem Brief.inverseBits {m t : X → ℕ} (p : Brief Γ m) (q : Brief Γ t) :
    Brief Γ (fun x => Pivot.inverseBits (m x) (t x)) :=
  p.add (p.add ((p.add q).mul p))

theorem Brief.numeratorBits {m n t a b : X → ℕ} (p : Brief Γ m) (q : Brief Γ n) (r : Brief Γ t) (s : Brief Γ a) (w : Brief Γ b) :
    Brief Γ (fun x => PosLag.numeratorBits (m x) (n x) (t x) (a x) (b x)) :=
  p.add ((q.add (((q.add w).mul q).add (p.inverseBits r))).add
    ((p.add s).mul (p.right q r)))

theorem Entries.trim (p : Entries Γ R) (q : Entries Γ fun x => ints (B x)) (s : Brief Γ n) :
    Entries Γ fun x => trimmed (B x) (R x) :=
  p.mul (q.pow s.order s) s

theorem Entries.reverse (p : Entries Γ fun x => ints (A x)) (q : Entries Γ fun x => ints (B x))
    (w : Entries Γ R) (u : Brief Γ m) (s : Brief Γ n) (z : Brief Γ t) :
    Entries Γ fun x => PosLag.reverse (A x) (B x) (Pivot.selectedInverse (R x)).1
      (Pivot.selectedInverse (R x)).2 (t x) := by
  obtain ⟨j,k⟩ := w.pivot u s
  exact (((q.pow s s).mul j s).mul (p.pow (u.right s z) u) u).divide k

end WilliamsSSE.Paper.Fast
end
