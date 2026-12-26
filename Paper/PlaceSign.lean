import Paper.PlaceTest

/-! # Torsion in the signed group and the contribution of the sign -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Central.Criteria
open Williams Williams.Components Williams.PositiveDelay Williams.StationaryTriangles
open WilliamsSSE.Signed (Mat)
open Matrix Polynomial NumberField
variable {n p d : ℕ} {A : Mat n n}
variable [ir : Fact (Irreducible (poly A))] [NeZero n]

theorem torsion (h : PrimitiveGraph A) (a : IsUnit (ints A)) (x : group A false) :
    IsOfFinOrder x ↔ x=1 ∨ x=negative A := by
  constructor
  · intro w
    have u : adjust h a x = 1 := by
      apply torsion_free a
      obtain ⟨k,b,y⟩ := w.exists_pow_eq_one
      exact isOfFinOrder_iff_pow_eq_one.mpr ⟨k,b,by rw [← map_pow,y,map_one]⟩
    simpa only [u,map_one,mul_one] using dichotomy h a x
  · rintro (rfl|rfl)
    · exact isOfFinOrder_iff_pow_eq_one.mpr ⟨1,Nat.one_pos,one_pow _⟩
    · exact isOfFinOrder_iff_pow_eq_one.mpr ⟨2,by decide,neg_square A⟩

omit ir in
theorem adjust_neg (h : PrimitiveGraph A) (a : IsUnit (ints A)) :
    adjust h a (negative A) = 1 := by
  apply Adjust.unique a (exists_adjust h a (negative A)).choose_spec
  exact .inr (by rw [matrix_one,show matrix (negative A) = -1 by rfl,neg_neg])

theorem sign_survives [Fact p.Prime] (h : PrimitiveGraph A) (a : IsUnit (ints A)) :
    (project (group A false) p (negative A)).toAdd ≠ 0 ↔ p=2 := by
  constructor
  · exact fun e => by_contra fun w => e (neg_trivial A w)
  · rintro rfl e
    have u : project (group A false) 2 (negative A) = 1 :=
      Multiplicative.toAdd.injective e
    obtain ⟨x,b⟩ := (project_eq _).mp u
    have t : IsOfFinOrder x :=
      isOfFinOrder_iff_pow_eq_one.mpr ⟨2*2,by decide,by rw [pow_mul,b,neg_square]⟩
    have s : x^2=1 := by
      rcases (torsion h a x).mp t with rfl|rfl
      · exact one_pow _
      · exact neg_square A
    have f : (negative A) = 1 := b.symm.trans s
    exact ordered_sign a (1:group A true) (show matrix (1:group A false) = -1 by rw [← f]; rfl)

end WilliamsSSE.Paper.Central.Criteria
end
