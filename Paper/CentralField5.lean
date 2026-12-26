import Paper.CentralPrime
import Mathlib.Tactic.LinearCombination

/-! # Frobenius certificate for the degree 5 example -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Central
open Polynomial
variable {n d : ℕ} {g : Fin n → ℤ} {R : Type} [CommRing R] {z : R}

namespace Model5

def g5 : Fin 5 → ℤ := ![1,0,3,0,1]

theorem relation (x : R) : Relation g5 x ↔ x^5 = 1 + 3*x^2 + x^4 := by
  simp [Relation,g5,Fin.sum_univ_succ]
  ring_nf

theorem no_base_root (x : ZMod 5) : ¬Relation g5 x := by
  rw [relation]
  revert x
  decide +kernel

variable {K : Type} [Field K] [CharP K 5] {x : K}

local instance : ExpChar K 5 := .prime (by decide)

theorem power10 (r : Relation g5 x) : x^10 = 1 + 2*x + 2*x^2 + 2*x^3 + 4*x^4 := by
  have h := (relation _).mp r
  have h5 : (5:K)=0 := by exact_mod_cast CharP.cast_eq_zero K 5
  rw [show 10=5+5 by rfl,pow_add,h]
  linear_combination (10 + 7*x + x^2 + x^3)*h + (2 + x + 7*x^2 + 4*x^3 + 4*x^4)*h5

theorem power15 (r : Relation g5 x) : x^15 = 1 + 2*x + x^2 + 2*x^3 + 4*x^4 := by
  have h := (relation _).mp r
  have h5 : (5:K)=0 := by exact_mod_cast CharP.cast_eq_zero K 5
  rw [show 15=10+5 by rfl,pow_add,power10 r,h]
  linear_combination (40 + 20*x + 6*x^2 + 4*x^3)*h + (8 + 4*x + 26*x^2 + 14*x^3 + 13*x^4)*h5

theorem power20 (r : Relation g5 x) : x^20 = x + 2*x^2 + 4*x^3 := by
  have h := (relation _).mp r
  have h5 : (5:K)=0 := by exact_mod_cast CharP.cast_eq_zero K 5
  rw [show 20=15+5 by rfl,pow_add,power15 r,h]
  linear_combination (39 + 19*x + 6*x^2 + 4*x^3)*h + (8 + 4*x + 25*x^2 + 13*x^3 + 13*x^4)*h5

theorem step2 (r : Relation g5 x) : (1 + 3*x^2 + x^4)^5 = 4 + 2*x + 3*x^2 + 2*x^4 := by
  have h5 : (5:K)=0 := by exact_mod_cast CharP.cast_eq_zero K 5
  rw [← frobenius_def]
  simp only [map_add,map_mul,map_ofNat,map_one,map_pow]
  rw [frobenius_def]
  linear_combination (3)*(power10 r) + (power20 r) + (x + x^2 + 2*x^3 + 2*x^4)*h5

theorem step3 (r : Relation g5 x) : (4 + 2*x + 3*x^2 + 2*x^4)^5 = 4 + 3*x + x^2 + 4*x^3 + 4*x^4 := by
  have h5 : (5:K)=0 := by exact_mod_cast CharP.cast_eq_zero K 5
  rw [← frobenius_def]
  simp only [map_add,map_mul,map_ofNat,map_pow]
  rw [frobenius_def]
  linear_combination (2)*((relation x).mp r) + (3)*(power10 r) + (2)*(power20 r) + (1 + x + 3*x^2 + 2*x^3 + 2*x^4)*h5

theorem step4 (r : Relation g5 x) : (4 + 3*x + x^2 + 4*x^3 + 4*x^4)^5 = 2 + 4*x + 3*x^2 + x^3 + 3*x^4 := by
  have h5 : (5:K)=0 := by exact_mod_cast CharP.cast_eq_zero K 5
  rw [← frobenius_def]
  simp only [map_add,map_mul,map_ofNat,map_pow]
  rw [frobenius_def]
  linear_combination (3)*((relation x).mp r) + (power10 r) + (4)*(power15 r) + (4)*(power20 r) + (2 + 2*x + 4*x^2 + 5*x^3 + 4*x^4)*h5

theorem step5 (r : Relation g5 x) : (2 + 4*x + 3*x^2 + x^3 + 3*x^4)^5 = x := by
  have h5 : (5:K)=0 := by exact_mod_cast CharP.cast_eq_zero K 5
  rw [← frobenius_def]
  simp only [map_add,map_mul,map_ofNat,map_pow]
  rw [frobenius_def]
  linear_combination (4)*((relation x).mp r) + (3)*(power10 r) + (power15 r) + (3)*(power20 r) + (2 + 2*x + 5*x^2 + 4*x^3 + 4*x^4)*h5

theorem fixed : Fixed g5 := by
  intro K _ _ x r
  have t (k : ℕ) : x^(5^(k+1))=(x^(5^k))^5 := by rw [pow_succ (5:ℕ) k,pow_mul]
  rw [t 4,t 3,t 2,t 1,pow_one,(relation x).mp r,step2 r,step3 r,step4 r,step5 r]

theorem irreducible : Irreducible ((polynomial g5).map (algebraMap ℤ ℚ)) :=
  irreducible_poly (by decide) no_base_root fixed

end Model5

end WilliamsSSE.Paper.Central
end

