import Paper.BilateralCompact

/-!
# Topological conjugacy and its characterization by finite windows
-/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Conjugacy
open scoped Classical

def Conjugate (G H : Graph) : Prop :=
  let : TopologicalSpace G.V := ⊥
  let : TopologicalSpace H.V := ⊥
  ∃ e : G.X ≃ₜ H.X, ∀ x : G.X, e (shift x 1) = shift (e x) 1

theorem topological_iff (G H : Graph) : Conjugate G H ↔ BlockEquivalent G H := by
  let : TopologicalSpace G.V := ⊥
  let : TopologicalSpace H.V := ⊥
  let : DiscreteTopology G.V := ⟨rfl⟩
  let : DiscreteTopology H.V := ⟨rfl⟩
  constructor
  · rintro ⟨e,he⟩
    let C : Code G H := ⟨e.toEquiv, commute_int e.toEquiv he⟩
    obtain ⟨p,hp⟩ := reads_of_continuous C e.continuous
    obtain ⟨q,hq⟩ := reads_of_continuous C.inv e.symm.continuous
    exact ⟨C,⟨p,p,hp⟩,⟨q,q,hq⟩⟩
  · rintro ⟨C, ⟨m,n,h⟩, ⟨a,b,g⟩⟩
    exact ⟨⟨C.e, h.continuous, g.continuous⟩, fun x => C.time x 1⟩

end WilliamsSSE.Paper.Conjugacy
end
