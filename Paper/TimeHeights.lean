import Paper.TimeSamples

/-! # Computing the integer thresholds of the scalar test -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Fast
open Polynomial
open Machine (Small)
open Machine.Bit
variable {X Y Z : Type} {n f g a b : X → ℕ}
variable {Γ : View X} {Δ : View Y} {Θ : View Z}
open Finset Orbit PerronTest

theorem Brief.coHeight {d h m : X → ℕ} (p : Brief Γ d) (q : Can Γ h) (r : Can Γ m) :
    Can Γ (fun x => PerronTest.coHeight (d x) (h x) (m x)) :=
  (p.add (.lit 2)).detCost p ((q.add r).add (.lit 1))

theorem Brief.rowHeight {d h m : X → ℕ} (p : Brief Γ d) (q : Can Γ h) (r : Can Γ m) :
    Can Γ (fun x => PerronTest.rowHeight (d x) (h x) (m x)) :=
  (((p.can.add (.lit 2)).mul (p.coHeight q r)).mul (p.coHeight q r))

theorem Brief.dotHeight {d h m n : X → ℕ} (p : Brief Γ d) (q : Can Γ h) (r : Can Γ m) (s : Can Γ n) :
    Can Γ (fun x => PerronTest.dotHeight (d x) (h x) (m x) (n x)) :=
  p.can.mul (((p.can.add (.lit 2)).mul (p.rowHeight q r)).mul s)

theorem Brief.scaleSize {d h m n l : X → ℕ} (p : Brief Γ d) (q : Can Γ h) (r : Can Γ m) (s : Can Γ n) (t : Brief Γ l) :
    Can Γ (fun x => PerronTest.scaleSize (d x) (h x) (m x) (n x) (l x)) :=
  ((p.can.add (.lit 2)).mul (((p.can.add (.lit 2)).mul q).power t)).mul
    ((p.rowHeight q r).add (p.dotHeight q r s))

theorem Brief.sampleSize {d n a b c : X → ℕ} (p : Brief Γ d) (q : Brief Γ n) (r : Brief Γ a) (s : Brief Γ b) (t : Brief Γ c) :
    Can Γ (fun x => PerronTest.sampleSize (d x) (n x) (a x) (b x) (c x)) :=
  p.scaleSize (p.radius t.exp) t.exp (q.rangeCost r s ((Brief.lit 2).mul q)).exp
    ((Brief.lit 2).mul q)

end WilliamsSSE.Paper.Fast
end
