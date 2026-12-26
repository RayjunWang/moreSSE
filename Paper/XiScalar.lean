import Paper.LatticeCharacter
import Mathlib.NumberTheory.NumberField.Basic

/-! # Scalar systems and their admissible field elements -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.LatticeCharacter
open Module LinearMap NumberField
variable {R K : Type} [CommRing R] [Field K]
  {n m k N i j : ℕ} {a b c d : K} {v w : SG.Vector N}

def scalar (a b c : R) (t : b*c=a^k) : System R k where
  A := Algebra.lmul ℤ R a
  U := Algebra.lmul ℤ R b
  V := Algebra.lmul ℤ R c
  comm := by rw [← map_mul,mul_comm,map_mul]
  rev := by rw [← map_mul,mul_comm,map_mul]
  left := by rw [← map_mul,mul_comm,t,map_pow]
  right := by rw [← map_mul,t,map_pow]

def action (a : K) {b : K} (u : b≠0) : System K 0 :=
  scalar a b b⁻¹ (by rw [pow_zero,mul_inv_cancel₀ u])

structure Clears (a b : K) (i : ℕ) : Prop where
  nonzero : b≠0
  up : IsIntegral ℤ (a^i*b)
  down : IsIntegral ℤ (a^i*b⁻¹)

def Allowed (a b : K) := ∃ i, Clears a b i

theorem Clears.mul (p : Clears a b i) (q : Clears a c j) : Clears a (b*c) (i+j) where
  nonzero := mul_ne_zero p.nonzero q.nonzero
  up := by rw [pow_add,mul_mul_mul_comm];exact p.up.mul q.up
  down := by rw [pow_add,mul_inv,mul_mul_mul_comm];exact p.down.mul q.down

theorem Allowed.mul (p : Allowed a b) (q : Allowed a c) : Allowed a (b*c) := by
  obtain ⟨i,u⟩ := p
  obtain ⟨j,w⟩ := q
  exact ⟨_,u.mul w⟩

theorem Allowed.one (a : K) : Allowed a 1 :=
  ⟨0,one_ne_zero,by simpa using (isIntegral_one : IsIntegral ℤ (1:K)),
    by simpa using (isIntegral_one : IsIntegral ℤ (1:K))⟩

theorem Allowed.inv (p : Allowed a b) : Allowed a b⁻¹ := by
  obtain ⟨i,u⟩ := p
  exact ⟨i,inv_ne_zero u.nonzero,u.down,by rw [inv_inv];exact u.up⟩

theorem Allowed.ne (p : Allowed a b) : b≠0 := p.choose_spec.nonzero

def unitGroup (a : K) : Subgroup Kˣ where
  carrier := {u | Allowed a u.val}
  one_mem' := Allowed.one a
  mul_mem' := fun {_ _} h e => Allowed.mul h e
  inv_mem' := by
    intro b p
    change Allowed a (↑b⁻¹)
    rw [Units.val_inv_eq_inv_val]
    exact Allowed.inv p

end WilliamsSSE.Paper.LatticeCharacter
end
