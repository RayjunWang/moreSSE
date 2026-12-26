import Paper.PrivateAlternation

/-! # Private-chain separation for every path length -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Subdivision
open Williams Williams.Restriction Williams.Restriction.Windows Williams.Restriction.Chains
open scoped Classical

variable {V E : Type} {n K d i j : ℕ}

variable {G : Weighted V E} {p : E → Prop} {A : Names G n} {D U F W : List ℕ}

theorem Parts.keeps {c : G.Trace d ↪ ℕ} (a : Parts G p K c D U)
    (w : ∀ x, A.word (c x) = G.view x) (l : ∀ x, A.len (c x) = d+1)
    (hK : 2 ≤ K) (hi : i ∈ U) : Common (G.retained K) A.len A.word i := by
  obtain ⟨x,h,rfl⟩ := (a.kept _).mp hi
  rw [Common,l,w]
  exact (h.retains hK).mpr h

theorem Parts.misses {c : G.Trace d ↪ ℕ} (a : Parts G p K c D U)
    (w : ∀ x, A.word (c x) = G.view x) (l : ∀ x, A.len (c x) = d+1)
    (hK : 2 ≤ K) (hi : i ∈ D) : ¬Common (G.retained K) A.len A.word i := by
  obtain ⟨x,h,rfl,e⟩ := a.omitted hi
  rw [Common,l,w]
  exact fun f => e ((h.retains hK).mp f)

theorem separated (a : Parts G p K A.left D U) (b : Parts G p K A.right F W)
    (hK : 2 ≤ K) (hd : d < K) :
    Network.Separated (A.graph p) d (D ++ F) (U ++ W) := by
  refine private_separation (A.realizes p) (G.distances K) hd ?_ ?_
  · intro i hi
    rcases List.mem_append.mp hi with h|h
    · exact a.misses A.read_left A.len_left hK h
    exact b.misses A.read_right A.len_right hK h
  intro i hi
  rcases List.mem_append.mp hi with h|h
  · exact a.keeps A.read_left A.len_left hK h
  exact b.keeps A.read_right A.len_right hK h

end WilliamsSSE.Paper.Subdivision
end
