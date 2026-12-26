import Paper.PartnerIndex

/-! # Independence of the identifying lag and of transient vertices -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Partners
open Williams Williams.Components Signed Actions SG Growth Colours
open Stationary
variable {m n r N : ℕ} {A : Mat m m} {B : Mat n n} {C : Mat r r}
  {a b : SG.Vector N}

theorem price_same (N : ℕ) (x y : Rep A B) : price N x = price N y := by
  let z := y.rev
  have w := chosen_spec N z
  have h := self_zero (x:=x.comp z) (WordCost.add x.lag.left (chosen_spec N x) w)
  have t := self_zero (x:=y.comp z) (WordCost.add y.lag.left (chosen_spec N y) w)
  rw [price,price,← sub_eq_zero,← QuotientAddGroup.mk_sub,QuotientAddGroup.eq_zero_iff]
  simpa using (stabilizer A N).sub_mem h t

theorem by_word (h : SSE ⟨n,B⟩ ⟨r,C⟩) :
    ∃ t : Rep B C, Realizes B C t.U := by
  obtain ⟨H,w⟩ := word_of_sse ((finite_chain _ _).mp h)
  obtain ⟨l,V,z,e,f⟩ := reverse_word w
  exact ⟨⟨H,V,l,0,w.comm,z.comm,e,f⟩,Actions.word w⟩

theorem price_sse (N : ℕ) (x : Rep A B) (y : Rep A C) (h : SSE ⟨n,B⟩ ⟨r,C⟩) :
    price N x = price N y := by
  obtain ⟨z,hz⟩ := by_word h
  refine Eq.trans ?_ (price_same N (x.comp z) y)
  rw [price_eq (x:=x.comp z) (WordCost.add x.lag.left (chosen_spec N x) (chosen_spec N z)),
    QuotientAddGroup.mk_add]
  have t := SG.necessary hz (chosen_spec N z)
  rw [← same_group x.lag] at t
  rw [(QuotientAddGroup.eq_zero_iff _).mpr (contains t),add_zero]
  rfl

end WilliamsSSE.Paper.Partners
end
