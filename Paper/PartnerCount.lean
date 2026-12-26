import Paper.PartnerCriterion

/-! # The primitive index formula given saturation of the character -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Partners
open Williams Williams.Components Signed Actions SG Growth Colours
open Stationary
variable {m n r N : ℕ} {A : Mat m m} {B : Mat n n} {C : Mat r r}
  {a b : SG.Vector N}

abbrev Fibre (A : Mat m m) := Classes ⟨m,A⟩

def invariant (N : ℕ) (x : Fibre A) : Labels A N := price N (assign x.out.property)

theorem computes (N : ℕ) (x : Partner ⟨m,A⟩) (z : Rep A x.val.2) :
    invariant N (point x) = price N z :=
  price_sse _ _ _ (point_eq.mp (point_out (point x)))

theorem separates (ha : PrimitiveGraph A) (t : Tail A N) :
    Function.Injective (invariant N (A:=A)) := by
  intro x y e
  exact out_eq ((price_iff ha t (assign x.out.property) (assign y.out.property)).mpr e)

def Saturated (A : Mat m m) (N : ℕ) :=
  ∀ v : SG.Vector N, ∃ (n : ℕ) (B : Mat n n) (x : Rep A B),
    PrimitiveGraph B ∧ value N (action x) = QuotientAddGroup.mk v

theorem onto (s : Saturated A N) : Function.Surjective (invariant N (A:=A)) := by
  intro y
  obtain ⟨v,rfl⟩ := QuotientAddGroup.mk_surjective y
  obtain ⟨n,B,z,_,h⟩ := s v
  let x : Partner ⟨m,A⟩ := ⟨⟨n,B⟩,is_partner z⟩
  refine ⟨point x,(computes N x z).trans ?_⟩
  rw [value_of_cost (chosen_spec N z),← sub_eq_zero,← QuotientAddGroup.mk_sub,
    QuotientAddGroup.eq_zero_iff] at h
  rw [price,← sub_eq_zero,← QuotientAddGroup.mk_sub,QuotientAddGroup.eq_zero_iff]
  exact contains h

theorem index_given (ha : PrimitiveGraph A) (t : Tail A N) (s : Saturated A N) :
    Nat.card (Fibre A) = (stabilizer A N).index :=
  Nat.card_congr (Equiv.ofBijective _ ⟨separates ha t,onto s⟩)

theorem upper_index (ha : PrimitiveGraph A) (t : Tail A N) :
    Nat.card (Fibre A) ≤ (stabilizer A N).index :=
  Nat.card_le_card_of_injective _ (separates ha t)

end WilliamsSSE.Paper.Partners
end
