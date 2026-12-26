import Paper.PrivateStarter

/-! # The initial incidence product is the subdivided adjacency, with multiplicity -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Subdivision
open Williams Williams.Restriction Williams.Restriction.Windows Williams.Restriction.Chains
open scoped Classical

variable {V E : Type} {n K d i j : ℕ}

variable {G : Weighted V E} {p : E → Prop} [Fintype V] [Fintype E]

def darts (G : Weighted V E) (p : E → Prop) (u v : G.Node) : Finset G.Dart :=
  Finset.univ.filter fun a => p a.1 ∧ G.source a = u ∧ G.target a = v

theorem first_step (G : Weighted V E) (p : E → Prop) (u v : G.Node) :
    joins G p (G.vertex u) (G.vertex v) = (darts G p u v).map G.edgeKey := by
  ext x
  simp only [joins,darts,Finset.mem_map,Finset.mem_filter,Finset.mem_univ,true_and]
  constructor
  · rintro ⟨h,f,r⟩
    refine ⟨x.2 0,⟨h.arcs 0,?_,?_⟩,Weighted.edge_of_legal h⟩
    · exact (h.src 0).trans ((Weighted.zero_ext _ _).mp f)
    exact (h.dst 0).trans ((Weighted.zero_ext _ _).mp r)
  rintro ⟨a,⟨h,f,r⟩,rfl⟩
  exact ⟨Weighted.edge_live h,(Weighted.zero_ext _ _).mpr f,(Weighted.zero_ext _ _).mpr r⟩

theorem zero_incidence {D U F W : List ℕ} {A : Names G 0}
    (a : Parts G p K A.left D U) (b : Parts G p K A.right F W)
    {u v : G.Node} (hu : G.live p u) (hv : G.live p v) {R : Type} [CommRing R] (t : R) :
    jump ((A.graph p).matrix t) (F ++ W) (A.left (G.vertex u)) (A.left (G.vertex v)) =
      -(t * (darts G p u v).card) := by
  rw [forward a b (Weighted.vertex_live hu) (Weighted.vertex_live hv),first_step,
    Finset.card_map]

end WilliamsSSE.Paper.Subdivision
end
