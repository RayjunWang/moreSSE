import Paper.RoundDelay
import Mathlib.RingTheory.Nilpotent.Basic

/-! # Exact translations on the coordinates of a nilpotent ideal -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Radical
open Module
variable {R : Type} [Ring R] [Algebra ℚ R] {J : Ideal R}
  {x y : R} {c : Dual ℚ R} {a b : ℚ} {u : Rˣ} {n h : ℕ}

section
omit [Algebra ℚ R]

def Principal (J : Ideal R) (x : R) := x-1 ∈ J

theorem principal_one (J : Ideal R) : Principal J 1 := by simp [Principal]

theorem Principal.mul (p : Principal J x) (q : Principal J y) : Principal J (x*y) := by
  have e : x*y-1=x*(y-1)+(x-1) := by rw [mul_sub,mul_one,sub_add_sub_cancel]
  rw [Principal,e]
  exact J.add_mem (J.mul_mem_left _ q) p

theorem Principal.inv (p : Principal J (u:R)) : Principal J (↑u⁻¹ : R) := by
  have h := J.mul_mem_left (↑u⁻¹:R) p
  rw [mul_sub,Units.inv_mul,mul_one] at h
  simpa [Principal,neg_sub] using J.neg_mem h

end

structure Shift (J : Ideal R) (c : Dual ℚ R) (x : R) (a : ℚ) : Prop where
  base : Principal J x
  change : ∀ y, Principal J y → c (x*y-1) = c (y-1)+a

theorem step (i : x ∈ J) (w : ∀ y ∈ J, c (x*y) = 0) : Shift J c (1+x) (c x) := by
  refine ⟨by simpa [Principal] using i,?_⟩
  intro y e
  have f : (1+x)*y-1=y-1+x+x*(y-1) := by
    rw [add_mul,one_mul,mul_sub,mul_one]
    abel
  rw [f,map_add,map_add,w _ e,add_zero]

theorem zero_shift (J : Ideal R) (c : Dual ℚ R) : Shift J c 1 0 :=
  ⟨principal_one _,fun _ _ => by rw [one_mul,add_zero]⟩

theorem Shift.mul (p : Shift J c x a) (q : Shift J c y b) : Shift J c (x*y) (a+b) := by
  refine ⟨p.base.mul q.base,fun z h => ?_⟩
  rw [mul_assoc,p.change _ (q.base.mul h),q.change _ h]
  abel

theorem Shift.inv (p : Shift J c (u:R) a) : Shift J c (↑u⁻¹:R) (-a) := by
  refine ⟨p.base.inv,fun z h => ?_⟩
  have t := p.change _ (p.base.inv.mul h)
  rw [← mul_assoc,Units.mul_inv,one_mul] at t
  rw [← sub_eq_add_neg]
  exact eq_sub_of_add_eq t.symm

theorem Shift.pow (p : Shift J c x a) (n : ℕ) : Shift J c (x^n) (n*a) := by
  induction n with
  | zero => simpa using zero_shift J c
  | succ n ih =>
    rw [pow_succ,Nat.cast_succ,add_mul,one_mul]
    exact ih.mul p

theorem Shift.zpow (p : Shift J c (u:R) a) (k : ℤ) : Shift J c ((u^k:Rˣ):R) (k*a) := by
  cases k with
  | ofNat k => simpa using p.pow k
  | negSucc k =>
    rw [zpow_negSucc,← inv_pow,Units.val_pow_eq_pow_val,Int.cast_negSucc,neg_mul]
    simpa using p.inv.pow (k+1)

end WilliamsSSE.Paper.Radical
end
