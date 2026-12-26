import Paper.TimeColumns
import Paper.IntegerScreen
import Mathlib.Data.Nat.Factorial.BigOperators

/-! # Polynomial-time arithmetic for the orbit test parameters -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Fast
open Polynomial
open Machine (Small)
open Machine.Bit
variable {X Y Z : Type} {n f g a b : X → ℕ}
variable {Γ : View X} {Δ : View Y} {Θ : View Z}
open Finset Orbit PerronTest

theorem Brief.factorial (p : Brief Γ a) : Can Γ (fun x => (a x).factorial) := by
  refine (p.product (u:=fun _ i => i+1) ?_).congr (fun _ => prod_range_add_one_eq_factorial _)
  intro Y Δ v i k _
  exact k.add (.lit 1)

theorem Brief.exp (p : Brief Γ a) : Can Γ (fun x => 2^a x) := (Can.lit 2).power p

theorem Brief.detCost {d k m : X → ℕ} (p : Brief Γ d) (q : Brief Γ k) (r : Can Γ m) :
    Can Γ (fun x => Orbit.detCost (d x) (k x) (m x)) :=
  q.factorial.mul ((p.can.mul r).power q)

theorem Brief.detBits {e d a : X → ℕ} (p : Brief Γ e) (q : Brief Γ d) (r : Brief Γ a) :
    Brief Γ (fun x => Orbit.detBits (e x) (d x) (a x)) :=
  (q.mul q).add ((p.add r).mul q)

theorem Brief.radBits {d a : X → ℕ} (p : Brief Γ d) (q : Brief Γ a) :
    Brief Γ (fun x => Orbit.radBits (d x) (a x)) :=
  ((Brief.lit 0).add (p.add q)).add (.lit 1)

theorem Brief.powered {d a t : X → ℕ} (p : Brief Γ d) (q : Brief Γ a) (r : Brief Γ t) :
    Brief Γ (fun x => Orbit.powered (d x) (a x) (t x)) :=
  (p.add q).mul r

theorem Brief.rangeCost {d a b t : X → ℕ} (p : Brief Γ d) (q : Brief Γ a) (r : Brief Γ b) (s : Brief Γ t) :
    Brief Γ (fun x => Orbit.rangeCost (d x) (a x) (b x) (t x)) :=
  p.add ((p.powered q s).add r)

theorem Brief.width {d a : X → ℕ} (p : Brief Γ d) (q : Brief Γ a) :
    Brief Γ (fun x => Orbit.width (d x) (a x)) :=
  p.powered q p

theorem Brief.inputWidth {d a b : X → ℕ} (p : Brief Γ d) (q : Brief Γ a) (r : Brief Γ b) :
    Brief Γ (fun x => Orbit.inputWidth (d x) (a x) (b x)) :=
  p.rangeCost q r p

theorem Brief.radius {d m : X → ℕ} (p : Brief Γ d) (q : Can Γ m) :
    Can Γ (fun x => Orbit.radius (d x) (m x)) :=
  (Can.lit 1).add (p.can.mul q)

theorem Brief.precision {d a b : X → ℕ} (p : Brief Γ d) (q : Brief Γ a) (r : Brief Γ b) :
    Brief Γ (fun x => PerronTest.precision (d x) (a x) (b x)) :=
  ((p.radBits r).mul p).add (((Brief.lit 1).add q).add r) |>.add (.lit 1)

end WilliamsSSE.Paper.Fast
end
