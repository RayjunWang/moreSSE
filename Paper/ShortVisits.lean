import Paper.Observed

/-! # Short cycles cannot enter a copy at a longer delay -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Decoration
open Williams WilliamsSSE.Periods Matrix
variable {I J K L T X Y : Type} {a b m n r d N : ℕ} [NeZero d]
  {A : Matrix I I ℕ} {B : Matrix J J ℕ} {C : Matrix K K ℕ}
  {P : Matrix I J ℕ} {Q : Matrix J I ℕ} {R : Matrix J K ℕ}
  {e : Fin m ≃ I} {f : Fin n ≃ J} {g : Fin r ≃ K}

open Williams.Action Williams.Subdivision
open Williams.Components (through path_join)
open scoped Fin.CommRing Fin.NatCast
variable [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] [Fintype K]

theorem site_path (x : Point d (number A e)) (i : Fin d) (n : ℕ) :
    (A^n) (site e x i) (site e x (i+n)) ≠ 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ,Nat.cast_succ,← add_assoc]
    exact through ih (Nat.ne_of_gt (Nat.zero_lt_of_lt (x.property (i+n))))

theorem site_closed (x : Point d (number A e)) (i : Fin d) :
    (A^d) (site e x i) (site e x i) ≠ 0 := by
  simpa using site_path x i d

omit [NeZero d] in
theorem nil_closed (h : Nil A) (hd : 0 < d) (i : I) : (A^d) i i = 0 := by
  obtain ⟨n,h⟩ := h
  by_contra w
  have aux (k : ℕ) : (A^(k*d)) i i ≠ 0 := by
    induction k with
    | zero => simp
    | succ k ih => rw [Nat.succ_mul]; exact path_join ih w
  have l := aux n
  obtain ⟨v,hv⟩ := Nat.exists_eq_add_of_le (Nat.le_mul_of_pos_right n hd)
  rw [hv,pow_add,h,Matrix.zero_mul,Matrix.zero_apply] at l
  contradiction

omit [Fintype K] in
theorem internal {A : Matrix I I ℕ} {C : Matrix I J ℕ} {B : Matrix J I ℕ}
    {T : Matrix J J ℕ} {Z : Matrix J K ℕ}
    (h : ∀ l, l < n → C*T^l*Z = 0) :
    fromBlocks A C B T ^ n * vcat 0 Z = vcat 0 (T^n*Z) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ',Matrix.mul_assoc,ih (fun l t => h _ (by omega)),blocks_vcat,
      Matrix.mul_zero,Matrix.mul_zero,zero_add,zero_add,← Matrix.mul_assoc,h _ (by omega),
      pow_succ' T,Matrix.mul_assoc]

omit [Fintype K] in
theorem no_arrival {A : Matrix I I ℕ} {C : Matrix I J ℕ} {B : Matrix J I ℕ}
    {T : Matrix J J ℕ} {Z : Matrix J K ℕ} {j : J}
    (y : (fromBlocks A C B T ^ d) (.inr j) (.inr j) ≠ 0) (q : Nil T)
    (h : ∀ l, l < d → C*T^l*Z = 0) {k : K}
    (single : ∀ l, Z l k ≠ 0 ↔ l = j) : False := by
  have b : (vcat (0 : Matrix I K ℕ) Z) (.inr j) k ≠ 0 := (single _).mpr rfl
  have u := through y b
  rw [internal h] at u
  change (T^d * Z) j k ≠ 0 at u
  apply u
  rw [Matrix.mul_apply]
  apply Finset.sum_eq_zero
  intro l _
  by_cases t : Z l k = 0
  · rw [t,mul_zero]
  · rw [(single _).mp t,nil_closed q (NeZero.pos d),zero_mul]

theorem no_copy {A : Matrix I I ℕ} {C : Matrix I (I ⊕ J) ℕ} {B : Matrix (I ⊕ J) I ℕ}
    {T : Matrix (I ⊕ J) (I ⊕ J) ℕ} {j : I}
    (y : (fromBlocks A C B T ^ d) (.inr (.inl j)) (.inr (.inl j)) ≠ 0)
    (q : Nil T) {E : Matrix I I ℕ}
    (h : ∀ l, C*T^l*first I J = pulse E a l) (s : d ≤ a ∨ ∀ l, E l j = 0) : False := by
  let Z : Matrix (I ⊕ J) Unit ℕ := (first I J).submatrix id (fun _ => j)
  apply no_arrival (Z := Z) (k := ()) y q
  · intro l u
    ext i k
    change (C*T^l*first I J) i j = 0
    rw [h,pulse]
    split
    · rename_i eq
      exact s.resolve_left (by omega) _
    · rfl
  · rintro (l|l)
    · change (1 : Matrix I I ℕ) l j ≠ 0 ↔ _
      simp [one_apply]
    · exact iff_of_false (fun h => h rfl) (by simp)

end WilliamsSSE.Paper.Decoration
end
