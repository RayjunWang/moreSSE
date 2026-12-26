import Paper.TimeParameter

/-! # Precision for the scalar comparison -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Fast
open Polynomial
open Machine (Small)
open Machine.Bit
variable {X Y Z : Type} {n f g a b : X → ℕ}
variable {Γ : View X} {Δ : View Y} {Θ : View Z}
open Finset Orbit PerronTest

theorem Brief.multBits {d b : X → ℕ} (p : Brief Γ d) (q : Brief Γ b) :
    Brief Γ (fun x => PerronTest.multBits (d x) (b x)) :=
  ((p.add (.lit 2)).add q).add q

theorem Brief.linBits {d b : X → ℕ} (p : Brief Γ d) (q : Brief Γ b) :
    Brief Γ (fun x => PerronTest.linBits (d x) (b x)) :=
  ((p.multBits q).add (p.multBits q)).add (.lit 1)

theorem Brief.opBits {d n b : X → ℕ} (p : Brief Γ d) (q : Brief Γ n) (r : Brief Γ b) :
    Brief Γ (fun x => PerronTest.opBits (d x) (n x) (b x)) :=
  (p.add (.lit 2)).detBits (q.mul q) (p.linBits r)

theorem Brief.solBits {d n b : X → ℕ} (p : Brief Γ d) (q : Brief Γ n) (r : Brief Γ b) :
    Brief Γ (fun x => PerronTest.solBits (d x) (n x) (b x)) :=
  p.multBits (p.opBits q r)

theorem Brief.leadBits {d n b : X → ℕ} (p : Brief Γ d) (q : Brief Γ n) (r : Brief Γ b) :
    Brief Γ (fun x => PerronTest.leadBits (d x) (n x) (b x)) :=
  (p.add (.lit 2)).detBits q (p.solBits q r)

theorem Brief.stabilityBits {d n b : X → ℕ} (p : Brief Γ d) (q : Brief Γ n) (r : Brief Γ b) :
    Brief Γ (fun x => PerronTest.stabilityBits (d x) (n x) (b x)) :=
  (p.opBits q r).add (p.leadBits q r)

theorem Brief.tableBits {d n b : X → ℕ} (p : Brief Γ d) (q : Brief Γ n) (r : Brief Γ b) :
    Brief Γ (fun x => PerronTest.tableBits (d x) (n x) (b x)) :=
  (p.add (.lit 2)).detBits q ((r.add r).add (.lit 1))

theorem Brief.ratioBits {d n b : X → ℕ} (p : Brief Γ d) (q : Brief Γ n) (r : Brief Γ b) :
    Brief Γ (fun x => PerronTest.ratioBits (d x) (n x) (b x)) :=
  p.multBits (p.tableBits (q.add (.lit 1)) r)

theorem Brief.judgeBits {d n b : X → ℕ} (p : Brief Γ d) (q : Brief Γ n) (r : Brief Γ b) :
    Brief Γ (fun x => PerronTest.judgeBits (d x) (n x) (b x)) :=
  ((p.tableBits q r).add (p.stabilityBits q (p.tableBits q r))).add (p.ratioBits q r)

end WilliamsSSE.Paper.Fast
end
