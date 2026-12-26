import Paper.BilateralClock
import Paper.BilateralLeast
import Paper.BilateralTopology

/-!
# Topological realization of the finite decorations
-/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Conjugacy
open WilliamsSSE.Periods
open WilliamsSSE.Signed (Mat)
open scoped Classical Fin.CommRing Fin.NatCast
open WilliamsSSE.Paper.Decoration
variable {m n r d : ℕ} [NeZero d] {A : Mat m m} {B : Mat n n} {C : Mat r r}
  {U : Mat m n} {u : Moves A B} {v : Moves B C}

def RealizesCycles (u : Moves A B) : Prop :=
  let : TopologicalSpace (edgeGraph A).V := ⊥
  let : TopologicalSpace (edgeGraph B).V := ⊥
  ∃ e : (edgeGraph A).X ≃ₜ (edgeGraph B).X,
    (∀ x k, e (shift x k) = shift (e x) k) ∧
    (∀ (d : ℕ) [NeZero d] (x : Point d A),
      e (periodicPath x) = periodicPath ((u d).functor x)) ∧
    (∀ (d : ℕ) [NeZero d] (x : Exact d A),
      e (exactEquiv A d x).val = (exactEquiv B d ((u d).iso.e x)).val)

theorem decorated_realization {a : ℕ} (w : Delayed A B a U u) : RealizesCycles u := by
  let : TopologicalSpace (edgeGraph A).V := ⊥
  let : TopologicalSpace (edgeGraph B).V := ⊥
  let : DiscreteTopology (edgeGraph A).V := ⟨rfl⟩
  let : DiscreteTopology (edgeGraph B).V := ⟨rfl⟩
  obtain ⟨F,_,h,g,k⟩ := delayed_action w
  exact ⟨⟨F.e,h.continuous,g.continuous⟩,F.time,k,fun d _ x => k d x.val⟩

end WilliamsSSE.Paper.Conjugacy
end
