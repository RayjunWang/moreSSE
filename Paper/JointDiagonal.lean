import Paper.JointTransfer

/-! # Keeping the specified component maps -/
set_option autoImplicit false
namespace WilliamsSSE.Paper.Joint
open Williams Williams.Components Williams.Action Matrix

variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
  [DecidableEq I] [DecidableEq J] [DecidableEq K]
  {g : I → ℕ} {h : J → ℕ} {d : K → ℕ} {n m l k : ℕ}
  {A P : Matrix I I ℕ} {B Q : Matrix J J ℕ} {C : Matrix K K ℕ}
  {H U : Matrix I J ℕ} {V Y : Matrix J I ℕ}
  {R : Matrix J K ℕ} {S : Matrix K J ℕ}

omit [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J] in
theorem fixed (p : Aligned g h U) : onLevel g h U = U := by
  ext x y
  by_cases t : U x y = 0
  · simp [onLevel,t]
  simp [onLevel,p x y t]

omit [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J] in
theorem plus (p : Aligned g h U) (t : Strictly g h H) :
    onLevel g h (U+H) = U := by
  ext x y
  by_cases e : g x = h y
  · have z : H x y = 0 := Classical.byContradiction fun a => (t x y a).ne e
    simp [onLevel,e,z]
  have z : U x y = 0 := Classical.byContradiction fun a => e (p x y a)
  simp [onLevel,e,z]

omit [DecidableEq J] in
theorem strict_series (a : Filtered g g P) (b : Filtered h h B)
    (y : Strictly h g Y) (n : ℕ) : Strictly h g (series B Y P n) := by
  induction n with
  | zero => intro i j w;simp [series] at w
  | succ n ih =>
    intro i j w
    rw [series,Matrix.add_apply] at w
    by_cases e : (B * series B Y P n) i j = 0
    · rw [e,zero_add] at w
      exact (y.right (a.pow n)) i j w
    exact (Strictly.left b ih) i j e

theorem recurrent_iff (a : Filtered g g A) : Recurrent A ↔ Recurrent (onLevel g g A) := by
  unfold Recurrent
  simp_rw [← on_pow a]
  simp [onLevel]

theorem extend (p : Lag P Q H V n) (a : Aligned g g P) (b : Aligned h h Q)
    (x : Aligned g h H) (y : Aligned h g V) {D : Matrix I I ℕ} (s : Strictly g g D)
    (e : A = P + P^n * D) :
    ∃ B W, Lag A B H W n ∧ Filtered h h B ∧ Filtered h g W ∧
      onLevel h h B = Q ∧ onLevel h g W = V := by
  have d := Strictly.left y.filtered s
  have z := (d.right x.filtered)
  have f := b.filtered.add z.filtered
  rw [e,← p.first,Matrix.mul_assoc]
  have r := strict_series a.filtered f d n
  exact ⟨_,_,transfer p (V*D),f,y.filtered.add r.filtered,plus b z,plus y r⟩

end WilliamsSSE.Paper.Joint
