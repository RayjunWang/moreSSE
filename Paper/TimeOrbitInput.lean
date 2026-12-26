import Paper.TimeRead

/-! # A single binary decision machine for the orbit test -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Fast
open Polynomial
open Machine (Small)
open Machine.Bit
variable {X Y Z : Type} {n f g a b : X → ℕ}
variable {Γ : View X} {Δ : View Y} {Θ : View Z}
open Matrix Williams.PositiveDelay
open Machine.Binary
open ShortLag (digits)
variable {A : X → WilliamsSSE.Square} {t : X → ℕ}

abbrev OrbitInput := Σ A : WilliamsSSE.Square, Fin A.1 → ℤ

def orbitCode (x : OrbitInput) := write x.1 (vector x.2+1)
def reachesCone (x : OrbitInput) := ∃ i : ℕ, 0 ≤ ints x.1.2 ^ i *ᵥ x.2

theorem orbit_read : Test (binary orbitCode) reachesCone := by
  have p : Can (binary orbitCode) (fun x => write x.1 (vector x.2+1)) := Can.tag
  have t := p.order (fun _ => Nat.succ_pos _)
  have a := p.square (fun _ => Nat.succ_pos _)
  have b : Can (binary orbitCode) (fun x => vector x.2) :=
    (p.skipSquare (fun _ => Nat.succ_pos _)).sub (.lit 1)
  exact a.orbit (Values.decode (u:=fun x => x.2) t b) t

theorem orbit_machine : Polytime (fun x => digits (orbitCode x)) orbitCode
    (fun x => bit (reachesCone x)) :=
  orbit_read.compute

end WilliamsSSE.Paper.Fast
end
