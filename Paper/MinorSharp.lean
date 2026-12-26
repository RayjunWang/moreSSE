import Paper.PivotGreedy

/-! # Embedding an adjugate without increasing the entry bound -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Pivot
open Matrix Finset
variable {m n k r t : ℕ} {Y : Z m n} {u : Fin k → Fin m} {v : Fin k → Fin n}

theorem row_pad (g : Function.Injective u) {C : Z k r} (b : Small t C) :
    Small t ((1 : Z m m).submatrix id u * C) := by
  intro i j
  by_cases p : ∃ a, u a = i
  · obtain ⟨a,rfl⟩ := p
    simpa [Matrix.mul_apply,Matrix.one_apply,g.eq_iff,ite_mul] using b a j
  push Not at p
  have h (a) : i ≠ u a := (p a).symm
  simp [Matrix.mul_apply,h]

theorem col_pad (g : Function.Injective u) {C : Z r k} (b : Small t C) :
    Small t (C * (1 : Z m m).submatrix u id) := by
  intro i j
  by_cases p : ∃ a, u a = j
  · obtain ⟨a,rfl⟩ := p
    simpa [Matrix.mul_apply,Matrix.one_apply,g.eq_iff,mul_ite] using b i a
  push Not at p
  simp [Matrix.mul_apply,p]

theorem sharp_minor (h : Small t Y) (e : (Y.submatrix u v).det ≠ 0) :
    Small ((m+t)*m) (embed u v (Y.submatrix u v).adjugate) := by
  have f : Function.Injective u := by
    intro a b p
    by_contra g
    exact e (det_zero_of_row_eq g (by ext j; simp [p]))
  have g : Function.Injective v := by
    intro a b p
    by_contra q
    exact e (det_zero_of_column_eq q (by intro i; simp [p]))
  have a := size Y ⟨u,v,e⟩
  exact col_pad f (row_pad g ((adj_size (h.sub u v) a).weaken (Nat.mul_le_mul_left _ a)))

theorem sharp_selected (h : Small t Y) :
    Small ((m+t)*m) (selectedInverse Y).1 :=
  sharp_minor h (selected Y).1

end WilliamsSSE.Paper.Pivot
end
