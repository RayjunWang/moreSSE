import Paper.DelayStable

/-! # The shear examples for forward delay and lag -/
set_option autoImplicit false
namespace WilliamsSSE.Paper.Words.Delay
open Finset Matrix Williams Williams.Components Williams.PositiveDelay
open WilliamsSSE.Signed (Mat)
variable {m n r k a b d j l : ℕ} {A : Mat m m} {B : Mat n n}
  {P : Mat m n} {Q : Mat n m} {R : Matrix (Fin m) (Fin n) ℤ}

namespace Shear

def S (x : ℤ) : Z 2 2 := !![1,x;0,1]
def U : Mat 2 2 := !![1,1;0,1]

theorem product (x y : ℤ) : S x * S y = S (x+y) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [S,Matrix.mul_apply,Fin.sum_univ_two,add_comm]

theorem zero : S 0 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [S]

theorem unit : ints U = S 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [U,S,ints_apply]

theorem power (k : ℕ) : (ints U)^k = S k := by
  induction k with
  | zero => simp [zero]
  | succ k ih => rw [pow_succ, ih,unit,product,Nat.cast_succ]

theorem positive {P : Mat 2 2} {h : ℤ} (e : ints P = S h) : 0 ≤ h := by
  have q : (P 0 1 : ℤ) = h := congrArg (fun M => M 0 1) e
  rw [← q]
  exact Int.natCast_nonneg _

def feasible (h : ℤ) (a k : ℕ) :=
  ∃ P Q : Mat 2 2, Lag U U P Q k ∧ ints P = S h * (ints U)^a

theorem exact_range (h : ℤ) (a k : ℕ) :
    feasible h a k ↔ 0 ≤ h + a ∧ h + a ≤ k := by
  constructor
  · rintro ⟨P,Q,p,e⟩
    rw [power,product] at e
    have d := (PositiveDelay.lag_iff.mpr p).first
    rw [power,e] at d
    have r : ints Q = S (-(h+a)+k) := by
      rw [← product,← d,← Matrix.mul_assoc,product,neg_add_cancel,zero,Matrix.one_mul]
    have z := positive r
    exact ⟨positive e,by omega⟩
  · rintro ⟨p,q⟩
    let i := (h+a).toNat
    let j := ((k : ℤ) - (h+a)).toNat
    have w : i+j = k := by unfold i j; omega
    refine ⟨U^i,U^j,⟨?_,?_,?_,?_⟩,?_⟩
    · rw [← pow_succ',pow_succ]
    · rw [← pow_succ',pow_succ]
    · rw [← pow_add,w]
    · rw [← pow_add,Nat.add_comm,w]
    · rw [ints_pow,power,power,product,show (i : ℤ) = h+a by unfold i; omega]

theorem sharp (H : ℕ) :
    IsLeast {a | ∃ k, feasible (-(H:ℤ)) a k} H ∧
    IsLeast {k | ∃ a, feasible (H:ℤ) a k} H := by
  simp only [IsLeast,Set.mem_ofPred_eq,mem_lowerBounds,exact_range]
  exact ⟨⟨⟨1,by omega⟩,fun _ ⟨_,p⟩ => by omega⟩,⟨⟨0,by omega⟩,fun _ ⟨_,p⟩ => by omega⟩⟩

end Shear

end WilliamsSSE.Paper.Words.Delay
