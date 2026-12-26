import Paper.BlockExpansion
import Paper.ShortRealize

/-!
# Ordered direct-limit isomorphism of a decorated expansion
-/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Conjugacy.HigherBlock
open WilliamsSSE.Periods Decoration
open WilliamsSSE.Signed (Mat)
open scoped Classical Fin.CommRing Fin.NatCast
variable {m n k l N : ℕ} {A : Mat m m} {B : Mat n n} {C : Mat k k}

open Williams.Components Stationary
variable {P : Mat m n} {u : Moves A B}

theorem lag (h : Raw A B P u) : ∃ k Q, Lag A B P Q k := by
  induction h with
  | @step _ _ A B P Q p q =>
    refine ⟨1,Q,?_,?_,?_,?_⟩
    · rw [← product p,← product q, Matrix.mul_assoc]
    · rw [← product p,← product q, Matrix.mul_assoc]
    · rw [pow_one, product p]
    · rw [pow_one, product q]
  | join _ _ h g =>
    obtain ⟨k,Q,p⟩ := h
    obtain ⟨j,V,q⟩ := g
    exact ⟨_,_,join_lag p q⟩

theorem ordered (h : Raw A B P u) :
    ∃ g : D A ≃ₗ[ℤ] D B, Ordered g ∧ Models g.symm.toLinearMap P 0 := by
  obtain ⟨k,Q,w⟩ := lag h
  let z : Rep A B := ⟨P,Q,k,0,w⟩
  exact ⟨(equiv (action z)).symm, (ordered_equiv _).inv, z.models⟩

theorem reverse_model {g : D A ≃ₗ[ℤ] D B}
    (d : Models g.symm.toLinearMap P 0) {Q : Mat n m} {v : Moves B A}
    (w : Delayed B A k Q v) (r : Q*P = B^k) : Models g.toLinearMap Q k := by
  have q : Models (delayed k w.word.comm) Q k := delayed_at k _
  have h := q.comp d
  rw [r, Nat.add_zero] at h
  have e := h.unique (Models.id B k)
  have t : delayed k w.word.comm = g.toLinearMap := by
    apply LinearMap.ext
    intro x
    have j := LinearMap.congr_fun e (g x)
    simpa using j
  rwa [t] at q

end WilliamsSSE.Paper.Conjugacy.HigherBlock
end
