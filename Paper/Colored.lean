import Paper.AlignedRoutes

/-! # Routes preserving all recorded visits in both orientations -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Decoration
open Williams Williams.Action Williams.Subdivision Williams.Rounding Williams.Rounding.Hub
open Matrix Sum PowerSeries
variable {I J Λ : Type} [Fintype I] [DecidableEq I]
variable {N k l : ℕ} {o : Option I → Λ}
variable {A B C D : Matrix I I S} {U V W : Matrix (Option I) (Option I) S}


structure Colored (N : ℕ) (o : Option I → Λ) (k : ℕ)
    (U V : Matrix (Option I) (Option I) S) (A B : Matrix I I S) : Prop where
  goes : Goes k U V A B
  left : Both N o (o none) (code U) (code V) (marks I) A
  right : Both N o (o none) (code Uᵀ) (code Vᵀ) (marks I) Bᵀ

namespace Colored

theorem valid (h : Colored N o k U V A B) : Valid U ∧ Valid V := h.goes.valid

theorem stay (p : Valid U) : Colored N o k U U 1 1 := by
  refine ⟨.stay p,.one (.id (code_finite p) _),?_⟩
  rw [transpose_one]
  exact .one (.id (code_finite (valid_swap p)) _)

theorem edge (v : Letter I l) (a : v.pos = true) (b : 0 < k) (c : k ≤ l)
    (h : Valid U) (d : 1 ≤ coeff v.degree ((1-U) (some v.i) (some v.j)))
    (z : N < v.degree ∨ o (some v.j) = o none) :
    Colored N o k U ((lift v).value.val*U) v.value.val 1 := by
  refine ⟨.edge v a b c h d,?_,?_⟩
  all_goals
    have e : (Rounding.Hub.lift v).value.val =
        transvection (some v.i) (some v.j) (X^v.degree : S) := by
      change transvection (some v.i) (some v.j) v.param = _
      rw [Letter.param,if_pos a]
    have p := code_action h (Rounding.Hub.lift v).neq (b.trans_le (c.trans v.lag)) d z
    have r : v.value.val = transvection v.i v.j (X^v.degree : S) := by
      change transvection v.i v.j v.param = _
      rw [Letter.param,if_pos a]
    have w := choose_marks (marks _) v.value.val p v.poly (by rw [r]; exact marks_shear _ _ _)
  · rw [r] at w
    rw [e,r]
    exact .shear v.neq _ w.1
  · rw [e,transpose_one]
    exact w.2

theorem hub (i : I) (l : ℕ) (b : 0 < l) (g : k ≤ l) (h : Valid U)
    (d : 1 ≤ coeff l ((1-U) (some i) none)) :
    Colored N o k U (transvection (some i) none (X^l : S)*U) 1 1 := by
  have p := code_action (k:=N) (o:=o) (blank:=o none) (i:=some i) (j:=none) h (by simp) b d (.inr rfl)
  have w := choose_marks (marks _) 1 p FiniteM.one (marks_hub _ _)
  refine ⟨.hub i l b g h d,.one w.1,?_⟩
  rw [transpose_one]
  exact w.2

theorem join (h : Colored N o k U V A B) (g : Colored N o k V W C D) :
    Colored N o k U W (C*A) (B*D) := by
  refine ⟨h.goes.join g.goes,h.left.join g.left,?_⟩
  rw [transpose_mul]
  exact h.right.join g.right

theorem dual (h : Colored N o k U V A B) : Colored N o k Uᵀ Vᵀ Bᵀ Aᵀ := by
  refine ⟨h.goes.dual,h.right,?_⟩
  rw [transpose_transpose,transpose_transpose,transpose_transpose]
  exact h.left

theorem back (h : Colored N o k U V A B)
    (x : C*A=1) (y : A*C=1) (z : D*B=1) (w : B*D=1) :
    Colored N o k V U C D :=
  ⟨h.goes.back x y z w,h.left.back x,h.right.back (by rw [← transpose_mul,w,transpose_one])⟩

theorem skip (p : Colored N o k U V 1 1) (q : Colored N o k V W A B) :
    Colored N o k U W A B := by simpa only [mul_one,one_mul] using p.join q

theorem then_skip (p : Colored N o k U V A B) (q : Colored N o k V W 1 1) :
    Colored N o k U W A B := by simpa only [one_mul,mul_one] using p.join q

theorem revert (p : Colored N o k U V 1 1) : Colored N o k V U 1 1 :=
  p.back (one_mul _) (one_mul _) (one_mul _) (one_mul _)

theorem high (t : N < k) (h : Goes k U V A B) : Colored N o k U V A B := by
  induction h with
  | stay p => exact .stay p
  | edge v a b c h d => exact .edge v a b c h d (.inl (t.trans_le (c.trans v.lag)))
  | hub i l b u h d => exact .hub i l b u h d
  | join _ _ ih ig => exact ih.join ig
  | dual _ ih => exact ih.dual
  | back _ e v a f ih => exact ih.back e v a f

end Colored

end WilliamsSSE.Paper.Decoration
end
