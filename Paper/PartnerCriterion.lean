import Paper.PartnerTransport

/-! # The complete invariant on partners of a growing primitive source -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Partners
open Williams Williams.Components Signed Actions SG Growth Colours
open Stationary
variable {m n r N : ℕ} {A : Mat m m} {B : Mat n n} {C : Mat r r}
  {a b : SG.Vector N}

theorem from_price (ha : PrimitiveGraph A) (t : Tail A N)
    (hb : Recurrent B) (hc : Recurrent C)
    (x : Rep A B) (y : Rep A C) (e : price N x = price N y) :
    SSE ⟨n,B⟩ ⟨r,C⟩ := by
  rw [price,price,← sub_eq_zero,← QuotientAddGroup.mk_sub,QuotientAddGroup.eq_zero_iff,
    denominator] at e
  obtain ⟨z,j,hj,h⟩ := e
  have s := WordCost.add z.lag.left (chosen_spec N z) (chosen_spec N y)
  apply realizes_sse (cross t (x.lag.primitive hb ha) (y.lag.primitive hc ha)
    x.lag (z.comp y).lag (chosen_spec N x) s ?_)
  rw [show chosen N z + chosen N y - chosen N x =
      chosen N z - (chosen N x - chosen N y) by abel,h,show chosen N z - (j + chosen N z) =
      -j by abel]
  exact (group A N).neg_mem hj

theorem price_iff (ha : PrimitiveGraph A) (t : Tail A N)
    (x : Rep A B) (y : Rep A C) :
    SSE ⟨n,B⟩ ⟨r,C⟩ ↔ price N x = price N y := by
  refine ⟨price_sse _ _ _,fun e => ?_⟩
  let b := trim ⟨n,B⟩
  let c := trim ⟨r,C⟩
  obtain ⟨w,_⟩ := by_word b.path
  obtain ⟨v,_⟩ := by_word c.path
  have f := price_sse N x (x.comp w) b.path
  have g := price_sse N y (y.comp v) c.path
  have h := from_price ha t b.live c.live (x.comp w) (y.comp v) (f.symm.trans (e.trans g))
  exact b.path.trans (h.trans (back c.path))

end WilliamsSSE.Paper.Partners
end
