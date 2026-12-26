import Paper.ForwardDelta

/-! # Changing the periodic alignment and testing realization in the forward direction -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Forward
open Williams Williams.Components Williams.PositiveDelay
open WilliamsSSE.Signed (Mat Chain)
open Periods Orbits Stationary Decoration
variable {m n l N K : ℕ} {A : Mat m m} {B : Mat n n} {C : Mat l l}
  {g : D A ≃ₗ[ℤ] D B} {f : D B ≃ₗ[ℤ] D C}

theorem change (h : 0 < N) (s : StationaryIso g) (p : Plan.Match N A B)
    (q : Plan.Match N B B) :
    delta h s (fun i => (p i).comp (q i)) =
      delta h s p - Obstruction.read h ((SG.plan N).value q) := by
  rw [inverse,inverse,Obstruction.change,neg_add,sub_eq_add_neg]

theorem compose (h : 0 < N) (s : StationaryIso g) (r : StationaryIso f)
    (p : Plan.Match N A B) (q : Plan.Match N B C) :
    delta h (r.join s) (fun i => (p i).comp (q i)) = delta h s p + delta h r q := by
  unfold delta Obstruction.delta
  erw [Plan.value_inverse (SG.plan N) p,Plan.value_inverse (SG.plan N) q,
    Plan.value_inverse (SG.plan N) (fun i => (p i).comp (q i)),
    Plan.value_comp (SG.plan N) p q,vector_comp N r s,← map_add]
  congr 1
  abel

theorem realization {v : SG.Vector N} (a : PrimitiveGraph A) (b : PrimitiveGraph B)
    (t : SG.Tail A N) (s : Ordered g) (w : WordValue N g v) :
    (WordAction g.symm ↔ v ∈ SG.group A N) ∧
    ∀ p : Plan.Match N A B, Induces g.symm p ↔ v = (SG.plan N).value p := by
  have u := ordered s
  have e : v = vector N (e:=g.symm) u.1 := vector_unique w (vector_spec N (e:=g.symm) u.1)
  rw [e]
  exact ⟨signed_criterion a b t u,mixing_named a b t u⟩

end WilliamsSSE.Paper.Forward
end
