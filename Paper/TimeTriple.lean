import Paper.TimeLag

/-! # Packing the two endpoints and a signed rectangle -/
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

abbrev Triple := Σ A : WilliamsSSE.Square, Σ B : WilliamsSSE.Square, Pivot.Z A.1 B.1

def tripleCode (z : Triple) := write z.1 (write z.2.1 (buffer z.2.2+1))
def tripleSize (z : Triple) := ShortLag.size z.1+ShortLag.size z.2.1+matrixSize z.2.2
def triples := binary tripleCode

theorem triple_injective : Function.Injective tripleCode := by
  rintro ⟨A,B,R⟩ ⟨A',B',R'⟩ h
  obtain ⟨a,t⟩ := write_injective (write B (buffer R+1)) (write B' (buffer R'+1)) h
  change A=A' at a
  subst A'
  obtain ⟨b,s⟩ := write_injective (buffer R+1) (buffer R'+1) t
  subst B'
  have := buffer_injective (Nat.add_right_cancel s)
  subst R'
  rfl

theorem triple_bits (z : Triple) : digits (tripleCode z) ≤ 18*tripleSize z+1 := by
  have t := buffer_bound z.2.2
  have a := ShortLag.order z.1
  rw [Fintype.card_fin] at a
  have e : buffer z.2.2+1+1 ≤ 2^(18*matrixSize z.2.2+3*z.1.1+1) := by
    rw [pow_succ]
    omega
  have q := (write_bounds z.2.1 (buffer z.2.2+1)).2.trans (Nat.mul_le_mul_left _ e)
  rw [← pow_add] at q
  have y := (write_bounds z.1 _).2.trans (Nat.mul_le_mul_left _ q)
  rw [← pow_add] at y
  have j := digit_bound (Nat.lt_of_succ_le y) (by omega)
  unfold tripleCode tripleSize
  omega

theorem triple_cost : Tiny tripleSize (fun z => digits (tripleCode z)) :=
  (((Tiny.const 18).mul Tiny.index).add (.const 1)).mono triple_bits

end WilliamsSSE.Paper.Fast
end
