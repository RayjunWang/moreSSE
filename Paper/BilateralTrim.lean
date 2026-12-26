import Paper.BilateralEraseCode
import Paper.BilateralExtend

/-!
# Trimming sources and sinks without hypotheses on the adjacency
-/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Conjugacy
open scoped Classical
variable {G H K : Graph} {m n a b : ℕ}

theorem trim (G : Graph) :
    ∃ J : Graph, Williams.Subdivision.SSE G.M J.M ∧ LocalPair G J ∧ Full J := by
  by_cases h : ∀ a, ∃ b, G.edge a b
  · by_cases k : ∀ a, ∃ b, G.edge b a
    · exact ⟨G,.same _,LocalPair.refl _,both_ways k h⟩
    · obtain ⟨a,ha⟩ := not_forall.mp k
      obtain ⟨J,p,q,t⟩ := trim (erase G a)
      have u := erase_step (G := G.back) a ha
      have v := erase_code (G := G.back) a ha
      exact ⟨J, u.dual.join p, v.flip.trans q, t⟩
  · obtain ⟨a,ha⟩ := not_forall.mp h
    obtain ⟨J,p,q,t⟩ := trim (erase G a)
    exact ⟨J,(erase_step a ha).join p,(erase_code a ha).trans q,t⟩
termination_by Fintype.card G.V
decreasing_by all_goals exact erase_small _

end WilliamsSSE.Paper.Conjugacy
end
