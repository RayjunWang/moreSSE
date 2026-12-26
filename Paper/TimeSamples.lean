import Paper.TimePrecision

/-! # Bit counts for the moment samples -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Fast
open Polynomial
open Machine (Small)
open Machine.Bit
variable {X Y Z : Type} {n f g a b : X → ℕ}
variable {Γ : View X} {Δ : View Y} {Θ : View Z}
open Finset Orbit PerronTest

theorem Brief.coBits {d a : X → ℕ} (p : Brief Γ d) (q : Brief Γ a) :
    Brief Γ (fun x => PerronTest.coBits (d x) (a x)) :=
  (p.add (.lit 2)).detBits p (((((p.radBits q).add q).add (.lit 1)).add (.lit 0)).add (.lit 1))

theorem Brief.weightBits {d a : X → ℕ} (p : Brief Γ d) (q : Brief Γ a) :
    Brief Γ (fun x => PerronTest.weightBits (d x) (a x)) :=
  ((p.add (.lit 2)).add (p.coBits q)).add (p.coBits q)

theorem Brief.dotBits {d a b : X → ℕ} (p : Brief Γ d) (q : Brief Γ a) (r : Brief Γ b) :
    Brief Γ (fun x => PerronTest.dotBits (d x) (a x) (b x)) :=
  p.add (((p.add (.lit 2)).add (p.weightBits q)).add r)

theorem Brief.scaleBits {d a b l : X → ℕ} (p : Brief Γ d) (q : Brief Γ a) (r : Brief Γ b) (s : Brief Γ l) :
    Brief Γ (fun x => PerronTest.scaleBits (d x) (a x) (b x) (l x)) :=
  ((p.add (.lit 2)).add (((p.add (.lit 2)).add (p.radBits q)).mul s)).add
    (((p.weightBits q).add (p.dotBits q r)).add (.lit 1))

theorem Brief.sampleBits {d n a b c : X → ℕ} (p : Brief Γ d) (q : Brief Γ n) (r : Brief Γ a) (s : Brief Γ b) (t : Brief Γ c) :
    Brief Γ (fun x => PerronTest.sampleBits (d x) (n x) (a x) (b x) (c x)) :=
  p.scaleBits t (q.rangeCost r s ((Brief.lit 2).mul q)) ((Brief.lit 2).mul q)

theorem Brief.steps {d n a b c : X → ℕ} (p : Brief Γ d) (q : Brief Γ n) (r : Brief Γ a) (s : Brief Γ b) (t : Brief Γ c) :
    Brief Γ (fun x => PerronTest.steps (d x) (n x) (a x) (b x) (c x)) :=
  p.precision (p.radBits t) (p.judgeBits q (p.sampleBits q r s t))

end WilliamsSSE.Paper.Fast
end
