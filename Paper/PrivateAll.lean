import Paper.PrivateCommon

/-! # A common finite catalogue at an arbitrary incidence stage -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Subdivision
open Williams Williams.Restriction Williams.Restriction.Windows Williams.Restriction.Chains
open scoped Classical

variable {V E : Type} {n K d i j : ℕ}

/-- Take the disjoint union of the two long-edge sets and one copy of the
short edges. Membership in each of the graphs is given by p and q. -/
theorem comparison [Fintype V] [Fintype E] (G : Weighted V E)
    {p q : E → Prop} (u : ∀ i, G.short K i → p i) (v : ∀ i, G.short K i → q i)
    (hK : 2 ≤ K) (hd : d < K) (n : ℕ) :
    ∃ (A : Names G n) (D U F W D' F' : List ℕ),
      Parts G p K A.left D U ∧ Parts G p K A.right F W ∧
      Parts G q K A.left D' U ∧ Parts G q K A.right F' W ∧
      Network.Separated (A.graph p) d (D ++ F) (U ++ W) ∧
      Network.Separated (A.graph q) d (D' ++ F') (U ++ W) ∧
      ∀ {R H : Type} [CommRing R] [Group H] (X : Roots R H) {t : R}, t^d = 0 →
        EqualCosts A p q D U F W D' F' X t := by
  obtain ⟨A⟩ := names G n
  obtain ⟨D,a⟩ := parts A.left u
  obtain ⟨F,b⟩ := parts A.right u
  obtain ⟨D',e⟩ := parts A.left v
  obtain ⟨F',f⟩ := parts A.right v
  refine ⟨A,D,_,F,_,D',F',a,b,e,f,separated a b hK hd,separated e f hK hd,?_⟩
  intro R H _ _ X t ht
  exact same_cost a b e f u v hK hd X ht

end WilliamsSSE.Paper.Subdivision
end
