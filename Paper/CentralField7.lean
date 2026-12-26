import Paper.CentralPrime
import Mathlib.Tactic.LinearCombination

/-! # Frobenius certificate for the degree 7 example -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Central
open Polynomial
variable {n d : ℕ} {g : Fin n → ℤ} {R : Type} [CommRing R] {z : R}

namespace Model7

def g7 : Fin 7 → ℤ := ![-1,17,33,28,23,0,0]

theorem relation (x : R) : Relation g7 x ↔ x^7 = -1 + 17*x + 33*x^2 + 28*x^3 + 23*x^4 := by
  simp [Relation,g7,Fin.sum_univ_succ]
  ring_nf

theorem no_base_root (x : ZMod 5) : ¬Relation g7 x := by
  rw [relation]
  revert x
  decide +kernel

variable {K : Type} [Field K] [CharP K 5] {x : K}

local instance : ExpChar K 5 := .prime (by decide)

theorem power10 (r : Relation g7 x) : x^10 = 2 + x + 4*x^2 + 3*x^3 + x^4 + 3*x^5 + 3*x^6 := by
  have h := (relation _).mp r
  have h5 : (5:K)=0 := by exact_mod_cast CharP.cast_eq_zero K 5
  rw [show 10=5+5 by rfl,pow_add]
  linear_combination (23 + x^3)*h + (-5 + 78*x + 151*x^2 + 128*x^3 + 109*x^4 + 6*x^5 + 5*x^6)*h5

theorem power15 (r : Relation g7 x) : x^15 = 3 + 2*x + 4*x^2 + x^3 + 3*x^4 + x^5 + 2*x^6 := by
  have h := (relation _).mp r
  have h5 : (5:K)=0 := by exact_mod_cast CharP.cast_eq_zero K 5
  rw [show 15=10+5 by rfl,pow_add,power10 r]
  linear_combination (157 + 72*x + x^2 + 3*x^3 + 3*x^4)*h + (-32 + 519*x + 1280*x^2 + 1357*x^3 + 1141*x^4 + 367*x^5 + 41*x^6)*h5

theorem power20 (r : Relation g7 x) : x^20 = 2 + 4*x + 4*x^4 := by
  have h := (relation _).mp r
  have h5 : (5:K)=0 := by exact_mod_cast CharP.cast_eq_zero K 5
  rw [show 20=15+5 by rfl,pow_add,power15 r]
  linear_combination (83 + 47*x + 3*x^2 + x^3 + 2*x^4)*h + (-17 + 272*x + 707*x^2 + 785*x^3 + 667*x^4 + 247*x^5 + 33*x^6)*h5

theorem power25 (r : Relation g7 x) : x^25 = x^2 + 3*x^3 + 2*x^4 + 4*x^5 + x^6 := by
  have h := (relation _).mp r
  have h5 : (5:K)=0 := by exact_mod_cast CharP.cast_eq_zero K 5
  rw [show 25=20+5 by rfl,pow_add,power20 r]
  linear_combination (4*x^2)*h + (-x^2 + 13*x^3 + 26*x^4 + 22*x^5 + 19*x^6)*h5

theorem power30 (r : Relation g7 x) : x^30 = 4 + x + 3*x^2 + x^3 + 4*x^4 + 3*x^5 + x^6 := by
  have h := (relation _).mp r
  have h5 : (5:K)=0 := by exact_mod_cast CharP.cast_eq_zero K 5
  rw [show 30=25+5 by rfl,pow_add,power25 r]
  linear_combination (121 + 26*x + 2*x^2 + 4*x^3 + x^4)*h + (-25 + 406*x + 886*x^2 + 855*x^3 + 728*x^4 + 160*x^5 + 38*x^6)*h5

theorem step2 (r : Relation g7 x) : (x^5)^5 = x^2 + 3*x^3 + 2*x^4 + 4*x^5 + x^6 := by
  rw [← frobenius_def]
  rw [map_pow]
  rw [frobenius_def]
  linear_combination (power25 r)

theorem step3 (r : Relation g7 x) : (x^2 + 3*x^3 + 2*x^4 + 4*x^5 + x^6)^5 = 4 + x + 3*x^2 + 4*x^3 + 4*x^6 := by
  have h5 : (5:K)=0 := by exact_mod_cast CharP.cast_eq_zero K 5
  rw [← frobenius_def]
  simp only [map_add,map_mul,map_ofNat,map_pow]
  rw [frobenius_def]
  linear_combination (power10 r) + (3)*(power15 r) + (2)*(power20 r) + (4)*(power25 r) + (power30 r) + (3 + 3*x + 4*x^2 + 3*x^3 + 6*x^4 + 5*x^5 + 2*x^6)*h5

theorem step4 (r : Relation g7 x) : (4 + x + 3*x^2 + 4*x^3 + 4*x^6)^5 = 3 + 2*x^3 + x^4 + x^5 + x^6 := by
  have h5 : (5:K)=0 := by exact_mod_cast CharP.cast_eq_zero K 5
  rw [← frobenius_def]
  simp only [map_add,map_mul,map_ofNat,map_pow]
  rw [frobenius_def]
  linear_combination (3)*(power10 r) + (4)*(power15 r) + (4)*(power30 r) + (7 + 3*x + 8*x^2 + 3*x^3 + 6*x^4 + 5*x^5 + 4*x^6)*h5

theorem step5 (r : Relation g7 x) : (3 + 2*x^3 + x^4 + x^5 + x^6)^5 = 4*x + 2*x^2 + x^3 + x^4 + 4*x^5 + x^6 := by
  have h5 : (5:K)=0 := by exact_mod_cast CharP.cast_eq_zero K 5
  rw [← frobenius_def]
  simp only [map_add,map_mul,map_ofNat,map_pow]
  rw [frobenius_def]
  linear_combination (2)*(power15 r) + (power20 r) + (power25 r) + (power30 r) + (3 + x + 2*x^2 + x^3 + 3*x^4 + x^5 + x^6)*h5

theorem step6 (r : Relation g7 x) : (4*x + 2*x^2 + x^3 + x^4 + 4*x^5 + x^6)^5 = 3 + 4*x + 4*x^2 + x^4 + 3*x^6 := by
  have h5 : (5:K)=0 := by exact_mod_cast CharP.cast_eq_zero K 5
  rw [← frobenius_def]
  simp only [map_add,map_mul,map_ofNat,map_pow]
  rw [frobenius_def]
  linear_combination (2)*(power10 r) + (power15 r) + (power20 r) + (4)*(power25 r) + (power30 r) + (2 + x + 3*x^2 + 4*x^3 + 4*x^4 + 6*x^5 + 2*x^6)*h5

theorem step7 (r : Relation g7 x) : (3 + 4*x + 4*x^2 + x^4 + 3*x^6)^5 = x := by
  have h5 : (5:K)=0 := by exact_mod_cast CharP.cast_eq_zero K 5
  rw [← frobenius_def]
  simp only [map_add,map_mul,map_ofNat,map_pow]
  rw [frobenius_def]
  linear_combination (4)*(power10 r) + (power20 r) + (3)*(power30 r) + (5 + 2*x + 5*x^2 + 3*x^3 + 4*x^4 + 5*x^5 + 3*x^6)*h5

theorem fixed : Fixed g7 := by
  intro K _ _ x r
  have t (k : ℕ) : x^(5^(k+1))=(x^(5^k))^5 := by rw [pow_succ (5:ℕ) k,pow_mul]
  rw [t 6,t 5,t 4,t 3,t 2,t 1,pow_one,step2 r,step3 r,step4 r,step5 r,step6 r,step7 r]

theorem irreducible : Irreducible ((polynomial g7).map (algebraMap ℤ ℚ)) :=
  irreducible_poly (by decide) no_base_root fixed

end Model7

end WilliamsSSE.Paper.Central
end

