import Paper.SelfComparison

/-! # Equality of orbit tests is equality of the whole permutation -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.SelfAction
open Williams Williams.PositiveDelay Williams.Components Matrix _root_.WilliamsSSE.Paper.Joint
open WilliamsSSE.Signed (Mat)
open WilliamsSSE.Linear (Lifts natural_iff postpone concat)
variable {m n p k l j q i N b d K : ℕ} {A : Mat m m} {B : Mat n n}
  {U V W Y : Mat m m} {X Z : Matrix (Fin m) (Fin m) ℤ} {E : Type}

theorem action_iff (c : Classifier A E) (s : Lag A A U V k) (t : Lag A A W Y l) :
    ints Y ∈ view A (ints U) ↔ c.permutation s = c.permutation t := by
  rw [test_iff s t]
  have h : c.permutation s = c.permutation t ↔ c.permutation s.flip = c.permutation t.flip :=
    inv_injective.eq_iff.symm
  rw [h]
  constructor
  · intro r
    apply Equiv.ext
    intro i
    obtain ⟨x,rfl⟩ := c.onto i
    rw [c.permutation_apply,c.permutation_apply]
    exact (c.test _ _).mp (r x)
  intro r x
  apply (c.test _ _).mpr
  rw [← c.permutation_apply,← c.permutation_apply,r]

theorem views_iff (c : Classifier A E) (s : Lag A A U V k) (t : Lag A A W Y l) :
    view A (ints U) = view A (ints W) ↔ c.permutation s=c.permutation t := by
  rw [← action_iff c s t]
  exact ⟨fun e => e.symm ▸ passes t,equal_views s t⟩

theorem time_same (c : Classifier A E) (s : Lag A A U V k) (t : Lag A A W Y l)
    (h : W=A^d*U) : c.permutation t=c.permutation s := by
  rw [← views_iff c t s,h,ints_mul,ints_pow,shift]

end WilliamsSSE.Paper.SelfAction
end
