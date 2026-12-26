import Paper.OrbitIntegerRoot

/-! # Integer matrix arithmetic with entrywise bounds -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Orbit
open Matrix Finset
variable {I J L : Type} [Fintype I] [Fintype J] [Fintype L]
  {d k m n r i j : ℕ} {a b z : ℂ}
  {V W : Matrix I I ℂ} {M P : Matrix I I ℤ}
  {x y : I → ℂ} {u v : J → ℂ}

omit [Fintype I] in
theorem height_iff : Height M m ↔ ∀ i j, |M i j| ≤ (m:ℤ) := by
  simp only [Height,← Int.ofNat_le,Int.natCast_natAbs]

omit [Fintype I] in
theorem Height.enlarge (p : Height M m) (t : m ≤ n) : Height M n :=
  fun i j => (p i j).trans t

omit [Fintype I] in
theorem Height.add (p : Height M m) (q : Height P n) : Height (M+P) (m+n) := by
  rw [height_iff] at *
  intro i j
  rw [Matrix.add_apply,Nat.cast_add]
  exact (abs_add_le _ _).trans (add_le_add (p i j) (q i j))

omit [Fintype I] in
theorem Height.sub (p : Height M m) (q : Height P n) : Height (M-P) (m+n) := by
  rw [height_iff] at *
  intro i j
  rw [Matrix.sub_apply,Nat.cast_add,sub_eq_add_neg]
  apply le_trans (abs_add_le ..)
  rw [abs_neg]
  exact add_le_add (p i j) (q i j)

theorem Height.mul (p : Height M m) (q : Height P n) :
    Height (M*P) (Fintype.card I*m*n) := by
  rw [height_iff] at *
  intro i j
  rw [Matrix.mul_apply,Nat.cast_mul,Nat.cast_mul,mul_assoc]
  apply le_trans (abs_sum_le_sum_abs _ _)
  have s := sum_le_sum (s:=univ) (fun k _ => (abs_mul (M i k) (P k j)).le.trans
    (mul_le_mul (p i k) (q k j) (abs_nonneg _) (by positivity)))
  simpa only [sum_const,card_univ,nsmul_eq_mul] using s

omit [Fintype I] in
theorem height_sum {D : J → Matrix I I ℤ} (p : ∀ j, Height (D j) m) :
    Height (∑ j, D j) (Fintype.card J*m) := by
  rw [height_iff]
  intro i k
  rw [Matrix.sum_apply,Nat.cast_mul]
  apply le_trans (abs_sum_le_sum_abs _ _)
  have s := sum_le_sum (s:=univ) (fun j _ => (height_iff.mp (p j)) i k)
  simpa only [sum_const,card_univ,nsmul_eq_mul] using s

end WilliamsSSE.Paper.Orbit
end
