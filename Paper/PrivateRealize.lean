import Paper.PrivateGraph

/-! # The actual incidence network obeys the path overlap rules -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Subdivision
open Williams Williams.Restriction Williams.Restriction.Windows Williams.Restriction.Chains
open scoped Classical

variable {V E : Type} {n K d i j : ℕ}

namespace Names
variable {G : Weighted V E}

theorem realizes (A : Names G n) (p : E → Prop) :
    Realizes (A.graph p) G.next A.len A.word where
  edge i j a ha := by
    rw [graph] at ha
    split at ha
    · rename_i h
      obtain ⟨x,u,rfl,rfl⟩ := h
      obtain rfl := List.mem_singleton.mp ha
      refine ⟨⟨?_,?_,?_⟩,?_,?_,by decide,?_,fun h => (Nat.zero_ne_one h).elim⟩
      · rw [A.len_left,A.len_right]; omega
      · exact Or.inr (by rw [A.len_left,A.len_right]; omega)
      · intro k hk
        rw [A.len_left,Nat.zero_add] at hk
        rw [A.read_left,A.read_right,Nat.zero_add]
        exact Weighted.front_eq x hk
      · rw [A.len_left]; omega
      · rw [A.len_right]; omega
      rw [A.len_right,A.read_right]
      exact u.valid
    split at ha
    · rename_i h
      obtain ⟨x,u,rfl,rfl⟩ := h
      obtain rfl := List.mem_singleton.mp ha
      refine ⟨⟨?_,Or.inl (by decide),?_⟩,?_,?_,by decide,?_,?_⟩
      · rw [A.len_left,A.len_right]; omega
      · intro k hk
        rw [A.len_right] at hk
        rw [A.read_right,A.read_left]
        exact (Weighted.rear_eq x (by omega)).symm
      · rw [A.len_right]; omega
      · rw [A.len_left]; omega
      · rw [A.len_left,A.read_left]
        exact u.rear.valid
      intro _
      rw [A.read_right,A.read_left]
      exact u.first
    exact (List.not_mem_nil ha).elim

end Names

end WilliamsSSE.Paper.Subdivision
end
