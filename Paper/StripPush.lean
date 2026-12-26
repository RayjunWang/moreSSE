import Paper.StripShape

/-! # Adjoining one factorization at the lower boundary -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Strip
open WilliamsSSE.Paper.Words Matrix Finset
open WilliamsSSE.Signed (Mat)
open scoped Classical
variable {I J K L : Type} [Fintype I]
  {m n r k d a b : ℕ} {A : Mat m m} {B : Mat n n} {U : Mat m n} {V : Mat n m}

omit [Fintype I] in
theorem at_start (A : Mat m m) :
    supported (Sum.inl : Fin m → Fin m ⊕ I) A =
      fromBlocks A 0 0 (0 : Rect I I) := by
  ext i j
  rcases i with i|i <;> rcases j with j|j <;>
    simp [supported,inc,Matrix.mul_apply,ite_mul,mul_ite,eq_comm]

omit [Fintype I] in
theorem at_end (e : Fin n → I) (B : Mat n n) :
    supported (fun i => Sum.inr (e i) : Fin n → Fin m ⊕ I) B =
      fromBlocks 0 0 0 (supported e B) := by
  ext i j
  rcases i with i|i <;> rcases j with j|j <;>
    simp [supported,inc,Matrix.mul_apply]

theorem inc_id (m : ℕ) : inc (id : Fin m → Fin m) = 1 := by
  ext i j
  simp [inc,Matrix.one_apply]

namespace Diagram
def empty (A : Mat m m) : Diagram (Fin m) A A 0 where
  level _ := 0
  bound _ := le_rfl
  left := id
  right := id
  lo := ⟨Function.injective_id,fun _ => rfl,fun i _ => ⟨i,rfl⟩⟩
  hi := ⟨Function.injective_id,fun _ => rfl,fun i _ => ⟨i,rfl⟩⟩
  R := 0
  S := 0
  up := fun _ _ h => (Nat.lt_irrefl 0 h).elim
  down := fun _ _ h => (Nat.lt_irrefl 0 h).elim
  balance := rfl

variable (P : Mat r m) (Q : Mat m r) (D : Diagram I (Q*P) B k)

def push : Diagram (Fin r ⊕ I) (P*Q) B (k+1) where
  level := Sum.elim (fun _ => 0) (fun i => D.level i+1)
  bound := by
    rintro (i|i)
    · exact Nat.zero_le _
    · exact Nat.succ_le_succ (D.bound i)
  left := Sum.inl
  right := fun j => .inr (D.right j)
  lo := by
    refine ⟨Sum.inl_injective,fun _ => rfl,?_⟩
    rintro (i|i) h
    · exact ⟨i,rfl⟩
    · exact (Nat.succ_ne_zero _ h).elim
  hi := by
    refine ⟨Sum.inr_injective.comp D.hi.inj,fun j => congrArg Nat.succ (D.hi.here j),?_⟩
    rintro (i|i) h
    · exact (Nat.succ_ne_zero _ h.symm).elim
    obtain ⟨v,rfl⟩ := D.hi.onto i (Nat.succ.inj h)
    exact ⟨v,rfl⟩
  R := fromBlocks 0 (P * inc D.left) 0 D.R
  S := fromBlocks 0 0 ((inc D.left)ᵀ * Q) D.S
  up := by
    rintro (i|i) (j|j) h <;> simp only [fromBlocks_apply₁₁,fromBlocks_apply₁₂,
      fromBlocks_apply₂₁,fromBlocks_apply₂₂,Matrix.zero_apply,Sum.elim_inl,Sum.elim_inr] at h ⊢
    · exact (Nat.lt_irrefl _ h).elim
    · obtain ⟨v,_,q⟩ := pos_mul.mp h
      have z : D.left v = j := by by_contra e; simp [inc,e] at q
      rw [← z,D.lo.here]
    · exact (Nat.lt_irrefl _ h).elim
    · exact congrArg Nat.succ (D.up h)
  down := by
    rintro (i|i) (j|j) h <;> simp only [fromBlocks_apply₁₁,fromBlocks_apply₁₂,
      fromBlocks_apply₂₁,fromBlocks_apply₂₂,Matrix.zero_apply,Sum.elim_inl,Sum.elim_inr] at h ⊢
    · exact (Nat.lt_irrefl _ h).elim
    · exact (Nat.lt_irrefl _ h).elim
    · obtain ⟨v,q,_⟩ := pos_mul.mp h
      have z : D.left v = i := by by_contra e; simp [inc,e] at q
      rw [← z,D.lo.here]
    · exact congrArg Nat.succ (D.down h)
  balance := by
    rw [at_start,at_end,fromBlocks_multiply,fromBlocks_multiply,fromBlocks_add,
      fromBlocks_add]
    have a : P * inc D.left * ((inc D.left)ᵀ*Q) = P*Q := by
      rw [Matrix.mul_assoc,← Matrix.mul_assoc (inc D.left),inc_unit D.lo.inj,Matrix.one_mul]
    have b : (inc D.left)ᵀ*Q*(P*inc D.left) = supported D.left (Q*P) := by
      simp only [supported,Matrix.mul_assoc]
    simp only [a,b,Matrix.mul_assoc P (inc D.left) D.S,D.from_left,← Matrix.mul_assoc D.R
      (inc D.left)ᵀ Q,D.into_left,Matrix.zero_mul,Matrix.mul_zero,zero_add,add_zero,D.balance]
    rw [add_comm (supported D.left _)]

end Diagram

end WilliamsSSE.Paper.Strip
end
