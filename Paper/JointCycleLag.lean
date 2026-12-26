import Paper.JointCyclePower

/-! # Repeating a rectangular equivalence on all phases -/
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

theorem spin_mul (x : A*U = U*B) :
    spin p A * copies p U = copies p U * spin p B := by
  apply all_rows
  intro i
  rw [← Matrix.mul_assoc,spin_at,Matrix.mul_assoc,copies_at,
    ← Matrix.mul_assoc (put i),copies_at,Matrix.mul_assoc U,spin_at,
    ← Matrix.mul_assoc,← Matrix.mul_assoc]
  congr 1
  rw [link,link]
  split
  · exact x
  rw [Matrix.one_mul,Matrix.mul_one]

theorem lift_lag (s : Lag A B U V n) :
    Lag (spin p A) (spin p B) (copies p U) (copies p V) (p*n) :=
  ⟨spin_mul s.left,spin_mul s.right,
    by rw [← copies_mul,s.first,copies_pow,pow_mul,spin_power],
    by rw [← copies_mul,s.last,copies_pow,pow_mul,spin_power]⟩

theorem live_spin (r : Recurrent A) : Recurrent (spin p A) := by
  intro i
  obtain ⟨n,u,v⟩ := r i.2
  refine ⟨p*n,Nat.mul_pos (NeZero.pos _) u,?_⟩
  rw [pow_mul,spin_power,← copies_pow]
  simpa [copies] using v

def lift (p : ℕ) [NeZero p] (x : Mark A) : Mark (spin p A) :=
  tagged (live_spin x.live) (lift_lag x.lag)

def base (p : ℕ) [NeZero p] (I : Type) : I ≃ Cell (level (I:=I) p) 0 where
  toFun i := ⟨(0,i),rfl⟩
  invFun x := x.val.2
  left_inv _ := rfl
  right_inv x := by
    apply Subtype.ext
    exact Prod.ext (Fin.ext x.property.symm) rfl

omit [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J] in
theorem copies_equal (U : Matrix I J ℕ) :
    (matched (level p) (level p) 0 (copies p U)).submatrix (base p I) (base p J) = U := by
  ext x y
  simp [matched,copies,base]

theorem back (A : Matrix I I ℕ) :
    (returnAt (level p) (spin p A) p).submatrix (base p I) (base p I) = A := by
  rw [returnAt,spin_power]
  exact copies_equal _

end Cycle

end WilliamsSSE.Paper.Joint
end
