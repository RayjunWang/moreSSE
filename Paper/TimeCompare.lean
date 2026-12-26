import Paper.TimePrices

/-! # Explicit integer tests for signs and nonvanishing -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Fast
open Polynomial
open Machine (Small)
open Machine.Bit
variable {X Y Z : Type} {n f g a b : X → ℕ}
variable {Γ : View X} {Δ : View Y} {Θ : View Z}
open Finset Orbit PerronTest
open Matrix
variable {d D h e m k l : X → ℕ} {z : X → ℤ} {V : ∀ x, PerronTest.Square (k x) ℤ}

theorem Signed.isPositive (p : Signed Γ z) (r : Can Γ h) (s : Can Γ D)
    (t : Brief Γ e) (u : Can Γ m) :
    Test Γ (fun x => PerronTest.isPositive (h x) (D x) (e x) (m x) (z x) = true) := by
  have y := Signed.natural r
  exact ((((Signed.natural s).mul (Signed.natural u)).mul (y.pow t)).lt
    (p.mul y)).congr fun _ => decide_eq_true_iff.symm

theorem Signed.nonzero (p : Signed Γ z) (r : Can Γ h) (s : Can Γ D)
    (t : Brief Γ e) (u : Can Γ m) :
    Test Γ (fun x => PerronTest.nonzero (h x) (D x) (e x) (m x) (z x) = true) :=
  ((p.isPositive r s t u).or (p.minus.isPositive r s t u)).congr
    fun _ => by simp only [PerronTest.nonzero,Bool.or_eq_true]

theorem Signed.square (p : Signed Γ z) : Signed Γ (fun x => (z x)^2) :=
  p.pow (.lit 2)

end WilliamsSSE.Paper.Fast
end
