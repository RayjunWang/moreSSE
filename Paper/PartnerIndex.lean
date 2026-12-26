import Paper.PartnerFinite
import Paper.TriangularImage

/-! # The quotient by the image of the stationary automorphism group -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Partners
open Williams Williams.Components Signed Actions SG Growth Colours
open Stationary
variable {m n r N : ℕ} {A : Mat m m} {B : Mat n n} {C : Mat r r}
  {a b : SG.Vector N}

theorem hit_neg (h : hit A N a) : hit A N (-a) := by
  obtain ⟨x,h⟩ := h
  have e : value N x⁻¹ = - value N x :=
    congrArg Multiplicative.toAdd (map_inv (character A N) x)
  exact ⟨x⁻¹,by rw [e,h,QuotientAddGroup.mk_neg]⟩

def stabilizer (A : Mat m m) (N : ℕ) : AddSubgroup (SG.Vector N) where
  carrier := {a | hit A N a}
  zero_mem' := hit_zero A N
  add_mem' := hit_add
  neg_mem' := hit_neg

abbrev Labels (A : Mat m m) (N : ℕ) := SG.Vector N ⧸ stabilizer A N

theorem contains : SG.group A N ≤ stabilizer A N := by
  intro a ha
  obtain ⟨x,h⟩ := hit_zero A N
  rw [QuotientAddGroup.mk_zero] at h
  exact ⟨x,h.trans ((QuotientAddGroup.eq_zero_iff _).mpr ha).symm⟩

def price (N : ℕ) (x : Rep A B) : Labels A N := QuotientAddGroup.mk (chosen N x)

theorem price_eq {x : Rep A B} (w : WordCost N A B x.U a) :
    price N x = QuotientAddGroup.mk a := by
  have e := SG.invariant (chosen_spec N x) w
  rw [← sub_eq_zero,← QuotientAddGroup.mk_sub,QuotientAddGroup.eq_zero_iff] at e
  rw [price,← sub_eq_zero,← QuotientAddGroup.mk_sub,QuotientAddGroup.eq_zero_iff]
  exact contains e

theorem self_zero {x : Rep A A} (w : WordCost N A A x.U a) :
    a ∈ stabilizer A N :=
  ⟨action x,value_of_cost (x:=x) w⟩

/-- The denominator of the index, explicitly as a sum of sets. -/
theorem denominator (A : Mat m m) (N : ℕ) (v : SG.Vector N) :
    v ∈ stabilizer A N ↔
    ∃ (x : Rep A A) (j : SG.Vector N), j ∈ SG.group A N ∧ v = j + chosen N x := by
  constructor
  · rintro ⟨y,h⟩
    obtain ⟨x,rfl⟩ := cases_action y
    rw [value_of_cost (chosen_spec N x)] at h
    refine ⟨x,v - chosen N x,?_,(sub_add_cancel _ _).symm⟩
    rw [← QuotientAddGroup.eq_zero_iff,QuotientAddGroup.mk_sub,h,sub_self]
  rintro ⟨x,j,h,rfl⟩
  exact (stabilizer A N).add_mem (contains h) (self_zero (x:=x) (chosen_spec _ _))

end WilliamsSSE.Paper.Partners
end
