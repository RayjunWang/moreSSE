import Paper.TimeOrbitInput
import Paper.StackDecision

/-! # Relating machine deadlines to the sum of input bit lengths -/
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

theorem Polytime.rebase (p : Polytime a f g) (q : Tiny n a) : Polytime n f g := by
  obtain ⟨R,t,k,M,P,w⟩ := p
  obtain ⟨Q,e⟩ := q
  refine ⟨R,t,k,M,P.comp Q,fun x => ?_⟩
  obtain ⟨y,⟨d,m,h,v⟩,s,c⟩ := w x
  exact ⟨y,⟨d,m,by rw [eval_comp];exact h.trans (growing P (e x)),v⟩,s,c⟩

theorem digit_bound {z b : ℕ} (v : z < 2^b) (h : 0<b) : digits z ≤ b := by
  rw [digits_eq]
  split
  · exact h
  exact Nat.size_le.mpr v

theorem number_bound (z : ℤ) : digits (number z) ≤ 2*digits z.natAbs := by
  have h := fits z.natAbs
  refine digit_bound ((Nat.pair_lt_max_add_one_sq ..).trans_le ?_) (by unfold digits;omega)
  rw [Nat.mul_comm 2,pow_mul]
  apply Nat.pow_le_pow_left
  omega

def vectorSize (z : Fin k → ℤ) := ∑ i, digits (z i).natAbs

theorem vector_bound (z : Fin k → ℤ) : vector z+1 ≤ 2^(6*vectorSize z) := by
  have h := (encode_bounds (fun i => number (z i)) 0).2
  rw [zero_add,mul_one] at h
  have q := sum_le_sum (s:=univ) fun i _ => number_bound (z i)
  rw [← mul_sum] at q
  apply h.trans
  apply Nat.pow_le_pow_right (by decide)
  unfold vectorSize
  omega

def matrixSize (M : Matrix (Fin k) (Fin l) ℤ) := ∑ i, vectorSize (M i)

theorem buffer_bound (M : Matrix (Fin k) (Fin l) ℤ) :
    buffer M+1 ≤ 2^(18*matrixSize M+3*k) := by
  have h := (encode_bounds (fun i => vector (M i)) 0).2
  rw [zero_add,mul_one] at h
  have q : (∑ i, digits (vector (M i))) ≤ ∑ i, (6*vectorSize (M i)+1) :=
    sum_le_sum (s:=univ) fun i _ => digit_bound ((Nat.lt_of_succ_le (vector_bound (M i))).trans_le
      (Nat.pow_le_pow_right (by decide) (Nat.le_succ _))) (Nat.succ_pos _)
  simp only [sum_add_distrib,← mul_sum,sum_const,card_univ,Fintype.card_fin,
    smul_eq_mul,mul_one] at q
  apply h.trans
  apply Nat.pow_le_pow_right (by decide)
  unfold matrixSize
  omega

end WilliamsSSE.Paper.Fast
end
