import Paper.PrivateKept

/-! # Equality of full pivot comparisons for two subdivided graphs -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Subdivision
open Williams Williams.Restriction Williams.Restriction.Windows Williams.Restriction.Chains
open scoped Classical

variable {V E : Type} {n K d i j : ℕ}

variable {G : Weighted V E} {p q : E → Prop} {A : Names G n}
  {D U F W D' F' : List ℕ} {R H : Type} [CommRing R] [Group H]

def EqualCosts (A : Names G n) (p q : E → Prop) (D U F W D' F' : List ℕ)
    (X : Roots R H) (t : R) : Prop :=
  ∀ (r : ℕ) (c : R) (z w : H), r ∉ (D ++ U) ++ (F ++ W) → r ∉ (D' ++ U) ++ (F' ++ W) →
    X.Rep z (normal (jump ((A.graph p).matrix t) W) U r c) →
    X.Rep w (normal (jump ((A.graph p).matrix t) U) W r c) →
    X.full ((A.graph p).matrix t) D U F W z w =
      X.full ((A.graph q).matrix t) D' U F' W z w

theorem same_cost (a : Parts G p K A.left D U) (b : Parts G p K A.right F W)
    (e : Parts G q K A.left D' U) (f : Parts G q K A.right F' W)
    (u : ∀ i, G.short K i → p i) (v : ∀ i, G.short K i → q i)
    (hK : 2 ≤ K) (hd : d < K) (X : Roots R H) {t : R} (ht : t^d = 0) :
    EqualCosts A p q D U F W D' F' X t := by
  intro r c z w hr hr' hz hw
  refine common_step ht (alternates a b) (alternates e f)
    (separated a b hK hd) (separated e f hK hd) hr hr' ?_ ?_ hz hw
  · intro i hi j hj
    obtain ⟨x,_,rfl⟩ := (a.kept _).mp hi
    obtain ⟨y,h,rfl⟩ := (b.kept _).mp hj
    simp only [A.out,h.mono u,h.mono v]
  intro j hj i hi
  obtain ⟨x,_,rfl⟩ := (a.kept _).mp hi
  obtain ⟨y,h,rfl⟩ := (b.kept _).mp hj
  simp only [A.back,h.mono u,h.mono v]

end WilliamsSSE.Paper.Subdivision
end
