import Paper.JointCycle

/-! # One circuit of the cyclic form -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Joint
open Williams Williams.Components Williams.Action Matrix

variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
  [DecidableEq I] [DecidableEq J] [DecidableEq K]
  {g : I → ℕ} {h : J → ℕ} {d : K → ℕ} {n m l k : ℕ}
  {A P : Matrix I I ℕ} {B Q : Matrix J J ℕ} {C : Matrix K K ℕ}
  {H U : Matrix I J ℕ} {V Y : Matrix J I ℕ}
  {R : Matrix J K ℕ} {S : Matrix K J ℕ}
open Actions
variable {E F : Type}

variable {p : ℕ}


namespace Cycle

variable [NeZero p]

theorem first (A : Matrix I I ℕ) (k : ℕ) (t : k < p) :
    put (I:=I) (0 : Fin p) * spin p A ^ k = put ⟨k,t⟩ := by
  induction k with
  | zero => rw [pow_zero,Matrix.mul_one];rfl
  | succ k ih =>
    rw [pow_succ,← Matrix.mul_assoc,ih (by omega),spin_at,link,
      if_neg (show k+1 ≠ p by omega),Matrix.one_mul]
    exact congrArg (put (I:=I)) (Fin.ext (Nat.mod_eq_of_lt t))

theorem round (A : Matrix I I ℕ) :
    put (I:=I) (0 : Fin p) * spin p A ^ p = A * put (I:=I) (0 : Fin p) := by
  have h := NeZero.pos p
  have j : p-1+1 = p := by omega
  rw [show spin p A ^ p = spin p A ^ (p-1)*spin p A by rw [← pow_succ,j],
    ← Matrix.mul_assoc,first _ _ (by omega),spin_at,link,if_pos j,
    show next (⟨p-1,by omega⟩ : Fin p) = 0 by ext;simp [next,j]]

theorem spin_power (A : Matrix I I ℕ) :
    spin p A ^ p = copies p A := by
  apply all_rows
  intro i
  rw [copies_at,← first A i.val i.isLt,Matrix.mul_assoc,← pow_add,add_comm,
    pow_add,← Matrix.mul_assoc,round,Matrix.mul_assoc]

omit [NeZero p] in
theorem copies_mul (p : ℕ) (U : Matrix I J ℕ) (R : Matrix J K ℕ) :
    copies p (U*R) = copies p U * copies p R := by
  apply all_rows
  intro i
  rw [← Matrix.mul_assoc,copies_at,copies_at,Matrix.mul_assoc,Matrix.mul_assoc,copies_at]

omit [NeZero p] in
theorem copies_pow (p : ℕ) (A : Matrix I I ℕ) (n : ℕ) :
    copies p (A^n) = copies p A ^ n := by
  induction n with
  | zero =>
    rw [pow_zero,pow_zero]
    apply all_rows
    intro i
    rw [copies_at,Matrix.one_mul,Matrix.mul_one]
  | succ n ih => rw [pow_succ,pow_succ,copies_mul,ih]

omit [Fintype I] in
theorem follows (A : Matrix I I ℕ) :
    Phases (level p) (spin p A) p := by
  refine ⟨NeZero.pos p,fun i => i.1.isLt,?_⟩
  intro i j h
  by_cases q : j.1 = next i.1
  · exact congrArg Fin.val q
  simp [spin,q] at h

end Cycle

end WilliamsSSE.Paper.Joint
end
