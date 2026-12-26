import Paper.RealSign

/-! # Normalizing the Perron data, including one-state returns -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Oscillation
open Matrix Finset Perron Marker
variable {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]
    {A : Matrix I I ℕ} {q : ℕ}

omit [Nonempty I] in
theorem dense [Nontrivial I] (h : ∀ i j, 0 < (A^q) i j) : Dense A (q+q) := by
  intro i j
  rw [pow_add,Matrix.mul_apply]
  have v := sum_le_sum (s:=univ) (fun k _ =>
    (show 1 ≤ (A^q) i k * (A^q) k j from Nat.mul_pos (h i k) (h k j)))
  simp only [sum_const,card_univ,smul_eq_mul,mul_one] at v
  exact Fintype.one_lt_card.trans_le v

structure Normal (A : Matrix I I ℕ) (r : ℝ) (w x : I → ℝ) (j : I) : Prop where
  weight : Weight (realM A) w r
  pos : ∀ i, 0 < x i
  eigen : realM A *ᵥ x = r • x
  top : x j = 1
  le : ∀ i, x i ≤ 1

theorem normal (a : 0 < q) (h : ∀ i j, 0 < (A^q) i j) : ∃ r w x j, Normal A r w x j := by
  cases subsingleton_or_nontrivial I with
  | inl s =>
    let j := Classical.arbitrary I
    have u (i : I) : i = j := Subsingleton.elim _ _
    have v : 0 < A j j := by
      by_contra! v
      have e : A = 0 := by
        ext i k
        rw [u i,u k]
        exact Nat.eq_zero_of_le_zero v
      have p := h j j
      rw [e,zero_pow a.ne',Matrix.zero_apply] at p
      omega
    have z : (1:ℝ) ≤ A j j := by exact_mod_cast v
    have c : (univ : Finset I) = {j} := by ext i; simp [u i]
    refine ⟨(A j j : ℝ),fun _ => 1,fun _ => 1,j,
      ⟨fun _ => one_pos,?_,?_,z⟩,fun _ => one_pos,?_,rfl,fun _ => le_rfl⟩
    · rw [c,sum_singleton]
    · funext i
      rw [u i]
      simp [vecMul,dotProduct,c,realM]
    · funext i
      rw [u i]
      simp [mulVec,dotProduct,c,realM]
  | inr s =>
    have f : Full A := ⟨q+q,by omega,dense h⟩
    obtain ⟨r,x,y,t⟩ := both f
    obtain ⟨j,_,hj⟩ := exists_max_image univ x univ_nonempty
    have z : 0 < ∑ i, y i := sum_pos (fun i _ => t.left.pos i) univ_nonempty
    have y' := t.left.scale (inv_pos.mpr z)
    have x' := t.right.scale (inv_pos.mpr (t.right.pos j))
    refine ⟨r,_,_,j,⟨y'.pos,?_,?_,t.right.larger.le⟩,x'.pos,x'.eq,?_,?_⟩
    · simp only [Pi.smul_apply,smul_eq_mul,← mul_sum,inv_mul_cancel₀ z.ne']
    · rw [← mulVec_transpose,← realM_T]
      exact y'.eq
    · exact inv_mul_cancel₀ (t.right.pos j).ne'
    · intro i
      change (x j)⁻¹ * x i ≤ 1
      rw [inv_mul_le_iff₀ (t.right.pos j),mul_one]
      exact hj i (mem_univ i)

end WilliamsSSE.Paper.Oscillation
end
