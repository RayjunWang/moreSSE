import Paper.CutSigns

/-! # All four elementary operations in the coefficient model -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Cuts
open Williams Williams.Action Williams.Subdivision Williams.Rounding
open Decoration Matrix PowerSeries Filter
variable {I J Λ : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
  {u v a b n k : ℕ} {o : I → Λ} {c : Λ}
  {F G H : ℕ → Matrix (I ⊕ J) (I ⊕ J) ℕ}
  {U V W Z : Matrix I I S}
local notation "M" => Matrix I I ℕ
local notation "B" => Matrix (I ⊕ J) (I ⊕ J) ℕ
variable {A D P : Chart I J}

omit [DecidableEq J] in
theorem negative {i j : I} (ne : i ≠ j) (safe : k ≤ a)
    (x : Tails A u v) (y : Tails D u v) (p : Minus A D (single i j 1) a u v) :
    Steps k A D (transvection i j (-((X : S)^(a+1)))) 1 := by
  have e : single i j (1 : ℕ) * single i j 1 = 0 := by simp [ne.symm]
  have q := p.turn e
  have h : Admits D A (single i j 1) a := by
    refine ⟨u+(a+1)+v,fun n hn m hm => ⟨y.later (by omega) (by omega),
      x.later (by omega) (by omega),q.same,q.low,?_,?_⟩⟩
    · exact fun j hj => q.left j (by omega)
    exact fun j hj => q.right j (by omega)
  exact .rev (.row ne safe h) (by rw [transvection_mul_transvection_same i j ne,
    neg_add_cancel,transvection_zero]) (Matrix.one_mul _)

omit [DecidableEq J] in
theorem column {i j : I} (ne : i ≠ j) (safe : k ≤ a)
    (p : Admits A.turn D.turn (single j i 1) a) :
    Steps k A D 1 (transvection i j ((X : S)^(a+1))) := by
  have h := (Steps.row ne.symm safe p).dual
  simp only [transpose_one,transvection,transpose_add,transpose_single] at h
  exact h

omit [DecidableEq J] in
theorem column_neg {i j : I} (ne : i ≠ j) (safe : k ≤ a)
    (x : Tails A u v) (y : Tails D u v) (p : Minus A.turn D.turn (single j i 1) a v u) :
    Steps k A D 1 (transvection i j (-((X : S)^(a+1)))) := by
  have h := (negative ne.symm safe x.turn y.turn p).dual
  simp only [transpose_one,transvection,transpose_add,transpose_single] at h
  exact h

end WilliamsSSE.Paper.Cuts
end
