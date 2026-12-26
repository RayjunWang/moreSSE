import Paper.PrivateEdges

/-! # Distances to the ends of a private chain -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Subdivision
open Williams Williams.Restriction Williams.Restriction.Windows Williams.Restriction.Chains
open scoped Classical

variable {V E : Type} {n K d i j : ℕ}

namespace Weighted
variable {G : Weighted V E}

def fromTail (G : Weighted V E) (K : ℕ) : G.Node → ℕ
  | .inl _ => 0
  | .inr c => if G.short K c.1 then 0 else c.2.val + 1

def toHead (G : Weighted V E) (K : ℕ) : G.Node → ℕ
  | .inl _ => 0
  | .inr c => if G.short K c.1 then 0 else G.delay c.1 - c.2.val

theorem before_step (c : G.Dart) (h : ¬G.retained K (G.target c)) :
    G.fromTail K (G.target c) = G.fromTail K (G.source c) + 1 := by
  rw [target] at h ⊢
  split at h
  · rename_i e
    rw [dif_pos e,source]
    change ¬G.short K c.1 at h
    rw [fromTail,if_neg h]
    split
    · rename_i hz
      rw [fromTail,hz]
    rw [fromTail,if_neg h]
    change c.2.val + 1 = c.2.val - 1 + 1 + 1
    omega
  exact (h trivial).elim

theorem after_step (K : ℕ) (c : G.Dart) :
    G.toHead K (G.source c) ≤ 1 + G.toHead K (G.target c) := by
  rw [source,target]
  have := c.2.isLt
  by_cases p : G.short K c.1 <;> split <;> split <;> simp [toHead,p] <;> omega

def distances (G : Weighted V E) (K : ℕ) : Private G.next (G.retained K) K where
  before := G.fromTail K
  after := G.toHead K
  on_good := by
    rintro (x|c) h
    · exact ⟨rfl,rfl⟩
    change G.short K c.1 at h
    simp [fromTail,toHead,h]
  on_bad := by
    rintro (x|c) h
    · exact (h trivial).elim
    change ¬G.short K c.1 at h
    have := c.2.isLt
    simp [fromTail,toHead,h]
    unfold short at h
    omega
  in_step := by
    rintro _ _ ⟨c,rfl,rfl⟩ h
    exact before_step c h
  out_step := by
    rintro _ _ ⟨c,rfl,rfl⟩
    exact after_step K c

end Weighted

end WilliamsSSE.Paper.Subdivision
end
