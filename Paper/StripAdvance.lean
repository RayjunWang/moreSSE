import Paper.StripRemark

/-! # Advancing the bound by one generation -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Strip
open WilliamsSSE.Paper.Words Matrix Finset
open WilliamsSSE.Signed (Mat)
open scoped Classical
variable {I J K L : Type} [Fintype I]
  {m n r k d a b : ℕ} {A : Mat m m} {B : Mat n n} {U : Mat m n} {V : Mat n m}

namespace Layered
variable {D : Diagram I A B k} {f : Layered D} {c : ℕ}

namespace Patch
variable {T : Type} [Fintype T] (p : f.Patch d c T)


def code : Subtype (p.mark.doneBy (d+1)) → Subtype (f.doneBy d) ⊕ T
  | ⟨.inl u,h⟩ => .inl ⟨u.val,f.fallback u.property h⟩
  | ⟨.inr t,_⟩ => .inr t

theorem unique_code : Function.Injective p.code := by
  rintro ⟨u,x⟩ ⟨v,y⟩ e
  cases u <;> cases v <;> simp [code,Subtype.ext_iff] at e ⊢ <;> assumption

theorem count_new (h : f.Upper d c) :
    Fintype.card (Subtype (p.mark.doneBy (d+1))) ≤ c + layerCap k c := by
  have a := Fintype.card_le_of_injective _ p.unique_code
  rw [Fintype.card_sum] at a
  exact a.trans (Nat.add_le_add h.count p.bound)

theorem go (h : f.Upper d c) : p.mark.Upper (d+1) (enlarge k c) := by
  have low : c ≤ enlarge k c := by unfold enlarge;omega
  refine ⟨h.cost_le.trans low,(p.count_new h).trans (Nat.le_add_right _ _),?_⟩
  intro i j q
  cases i with
  | inl u =>
    rw [oldR,oldS]
    cases j with
    | inl v =>
      have a : f.ready (d+1) v.val := q
      have b : f.ready d v.val := ⟨a.1,f.fallback v.property a.2⟩
      have x := h.size (i:=u.val) b
      exact ⟨x.1.trans low,x.2.trans low⟩
    | inr t =>
      have b : columnCap c ≤ enlarge k c := Nat.le_add_left _ _
      exact ⟨(p.small u.val t).1.trans b,(p.small u.val t).2.trans b⟩
  | inr t =>
    have x : (p.rebuild.R+p.rebuild.S) (.inr t) j = 0 := by
      apply Nat.eq_zero_of_not_pos
      intro e
      exact p.mark.old (p.mark.earlier e q) (p.index t).property
    simp [Matrix.add_apply] at x
    simp [x]

end Patch

end Layered

end WilliamsSSE.Paper.Strip
end
