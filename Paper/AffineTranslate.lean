import Paper.AffineNames

/-! # An affine formula in the primitive quotient of periodic characters -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.AffineLabels
open Williams Williams.Components Matrix Stationary _root_.WilliamsSSE.Paper.Joint
open WilliamsSSE.Signed (Mat)
variable {I J D : Type} [Fintype I] [Fintype J] [Fintype D]
    [DecidableEq I] [DecidableEq J] [DecidableEq D] {m n p k d q N K i j : ℕ}
    {A : Matrix I I ℕ} {B : Matrix J J ℕ} {C : Matrix D D ℕ}
    {U : Matrix I J ℕ} {V : Matrix J I ℕ} {R : Matrix J D ℕ} {S : Matrix D J ℕ}
    {g : I → ℕ} {h : J → ℕ}
variable {M : Mat m m} {T : Mat n n} {P : Mat m n} {Q : Mat n m}

theorem translated (s : Lag M T P Q k) {a : SG.Vector N} (h : SG.WordCost N M T P a)
    (x : Mark T) : bill N (pre s x) =
      (QuotientAddGroup.mk (a + chosen N (record x)) : Values M N) := by
  apply value_of_cost (x:=record (pre s x))
  have z := SG.WordCost.add s.left h (chosen_spec N (record x))
  change SG.WordCost N M (matrix x) ((P*x.U).submatrix (Equiv.refl _) (number x)) _
  rw [← Matrix.submatrix_mul_equiv _ _ _ (Equiv.refl (Fin n))]
  exact z

theorem sum_mod {a b e f : SG.Vector N} :
    (QuotientAddGroup.mk a : Values M N) + QuotientAddGroup.mk b =
      QuotientAddGroup.mk e + QuotientAddGroup.mk f ↔ a+b-(e+f) ∈ SG.group M N := by
  rw [← sub_eq_zero,← QuotientAddGroup.mk_add,← QuotientAddGroup.mk_add,
    ← QuotientAddGroup.mk_sub,QuotientAddGroup.eq_zero_iff]

theorem translates (s : Lag M T P Q k) (x y z w : Mark T)
    (e : bill N x + bill N y = bill N z + bill N w) :
    bill N (pre s x) + bill N (pre s y) = bill N (pre s z) + bill N (pre s w) := by
  obtain ⟨a,h⟩ := SG.exists_cost N s
  rw [translated s h,translated s h,translated s h,translated s h,sum_mod]
  rw [SG.same_group s,show (a + chosen N (record x)) + (a + chosen N (record y)) -
    ((a + chosen N (record z)) + (a + chosen N (record w))) =
    chosen N (record x) + chosen N (record y) -
    (chosen N (record z) + chosen N (record w)) by abel]
  exact sum_mod.mp e

end WilliamsSSE.Paper.AffineLabels
end
