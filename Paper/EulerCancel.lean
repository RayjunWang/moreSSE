import Paper.EulerParameter

/-! # Cancellation loses exactly the number of shifted positions -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Euler
open Williams Williams.Restriction Williams.Restriction.Stable
open Williams.Restriction.Truncation Williams.Layer
open Symbols (plus plus_mul)
open Residues Finset
variable {m n i j l : ℕ}
variable {x y z : A m}

open Polynomial

theorem zero_mod (p : Polynomial ℤ) :
    reduce m p=0 ↔ X^m ∣ p := by
  exact (Ideal.Quotient.eq_zero_iff_mem (I:=modulus m)).trans Ideal.mem_span_singleton

theorem cancel (e : i+n=m+1)
    (w : T m^i*x=0) : downgrade (show n ≤ m+1 by omega) x=0 := by
  obtain ⟨p,rfl⟩ := (show Function.Surjective (reduce (m+1)) from Ideal.Quotient.mk_surjective) x
  rw [downgrade_reduce,zero_mod]
  rw [T,tau,← map_pow,← map_mul,zero_mod] at w
  have t : (X:Polynomial ℤ)^(m+1)=X^i*X^n := by rw [← pow_add,e]
  rw [t] at w
  exact (mul_dvd_mul_iff_left (pow_ne_zero i X_ne_zero)).mp w

theorem cancel_one (w : T m*x=T m*y) :
    downgrade (Nat.le_succ m) x=downgrade (Nat.le_succ m) y := by
  rw [← sub_eq_zero,← map_sub]
  exact cancel (i:=1) (by omega) (by rw [pow_one,mul_sub,w,sub_self])

theorem initial_zero (h : i ≤ m) (w : T m^i*x=0) : ev m x=0 := by
  have d : m+1-i ≤ m+1 := by omega
  have v := cancel (n:=m+1-i) (by omega) w
  have h' : 0 < m+1-i := by omega
  rw [ev,← aug_downgrade d h',RingHom.comp_apply,v,map_zero]

theorem initial_unique (h : i ≤ m) (w : T m^i*x=T m^i*y) : ev m x=ev m y := by
  rw [← sub_eq_zero,← map_sub]
  exact initial_zero h (by rw [mul_sub,w,sub_self])

end WilliamsSSE.Paper.Euler
end
