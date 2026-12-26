import Paper.Character

/-!
# Transport in the actual periodic character groups
-/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.ReturnLabels
open WilliamsSSE.Signed (Mat)
open Stationary

variable {m n d N L H : ℕ} {A : Mat m m} {B : Mat n n} {C : Mat d d}

theorem group_eq (x : Actions A B) (N : ℕ) : SG.group B N = SG.group A N := by
  obtain ⟨w,rfl⟩ := cases_action x
  exact (SG.same_group w.lag N).symm

/-- The matched component uses the same period cutoff and has the
same periodic subgroup. On vectors the map is the identity. -/
def along (x : Actions A B) (e : N = L) : Values B L ≃+ Values A N := by
  subst L
  exact QuotientAddGroup.quotientAddEquivOfEq (group_eq x N)

theorem along_mk (x : Actions A B) (v : SG.Vector N) :
    along x (N:=N) rfl (QuotientAddGroup.mk v) = QuotientAddGroup.mk v := rfl

theorem along_comp (x : Actions A B) (y : Actions B C)
    (e : N = L) (f : L = H) (z : Values C H) :
    along (compose x y) (e.trans f) z = along x e (along y f z) := by
  subst H L
  obtain ⟨v,hv⟩ := QuotientAddGroup.mk'_surjective (SG.group C N) z
  change (QuotientAddGroup.mk v : Values C N) = z at hv
  rw [← hv,along_mk,along_mk,along_mk]

theorem value_comp (x : Actions A B) (y : Actions B C) (e : N = L) :
    value N (compose x y) = value N x + along x e (value L y) := by
  subst L
  obtain ⟨u,rfl⟩ := cases_action x
  obtain ⟨v,rfl⟩ := cases_action y
  have t := SG.WordCost.add u.lag.left (chosen_spec N u) (chosen_spec N v)
  change value N (action (u.comp v)) = _
  rw [value_of_cost (x:=u.comp v) t,value_of_cost (chosen_spec N u),
    value_of_cost (chosen_spec N v),along_mk,QuotientAddGroup.mk_add]

end WilliamsSSE.Paper.ReturnLabels
end
