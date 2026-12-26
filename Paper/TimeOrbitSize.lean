import Paper.TimeCodec

/-! # Polynomial time on the ordinary entry length for Theorem 20.3 -/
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
open Finset
variable {k l : ℕ}

def orbitSize (x : OrbitInput) := ShortLag.size x.1 + vectorSize x.2

theorem orbit_bits (x : OrbitInput) : digits (orbitCode x) ≤ 6*orbitSize x+1 := by
  have t := vector_bound x.2
  have e : vector x.2+1+1 ≤ 2^(6*vectorSize x.2+1) := by rw [pow_succ];omega
  have z := (write_bounds x.1 (vector x.2+1)).2.trans (Nat.mul_le_mul_left _ e)
  rw [← pow_add] at z
  have j := digit_bound (Nat.lt_of_succ_le z) (by omega)
  unfold orbitCode orbitSize
  omega

theorem orbit_time : Polytime orbitSize orbitCode (fun x => bit (reachesCone x)) :=
  orbit_machine.rebase ((((Tiny.const 6).mul Tiny.index).add (.const 1)).mono orbit_bits)

end WilliamsSSE.Paper.Fast
end
