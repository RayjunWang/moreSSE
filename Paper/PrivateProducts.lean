import Paper.PrivateBack

/-! # No omitted intermediate path connects two retained paths -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Subdivision
open Williams Williams.Restriction Williams.Restriction.Windows Williams.Restriction.Chains
open scoped Classical

variable {V E : Type} {n K d i j : ℕ}

variable {G : Weighted V E} {p : E → Prop}

theorem Weighted.Legal.both {z : G.Trace (n+1)} (hz : G.Legal p z) (hK : 2 ≤ K)
    (x : G.Legal (G.short K) (G.front z)) (y : G.Legal (G.short K) (G.rear z)) :
    G.Legal (G.short K) z := by
  apply (hz.retains hK).mp
  intro i hi
  by_cases h : i < n+1
  · rw [← Weighted.front_eq z h]
    exact (x.retains hK).mpr x i h
  have k : i-1 < n+1 := by omega
  have a := (y.retains hK).mpr y _ k
  rwa [Weighted.rear_eq z k,show 1+(i-1)=i by omega] at a

variable {A : Names G n} {D U F W : List ℕ} {R : Type} [CommRing R]

theorem retained_joins [Fintype V] [Fintype E] (hK : 2 ≤ K) (h : ∀ e, G.short K e → p e)
    {x y : G.Trace n} (hx : G.Legal (G.short K) x) (hy : G.Legal (G.short K) y) :
    joins G p x y = joins G (G.short K) x y := by
  ext z
  simp only [joins, Finset.mem_filter, Finset.mem_univ,true_and]
  constructor
  · rintro ⟨v,rfl,rfl⟩
    exact ⟨v.both hK hx hy,rfl,rfl⟩
  exact fun v => ⟨v.1.mono h,v.2⟩

theorem retained_products [Fintype V] [Fintype E] (hK : 2 ≤ K)
    (h : ∀ e, G.short K e → p e) (a : Parts G p K A.left D U)
    (b : Parts G p K A.right F W) (t : R) :
    (∀ x y : G.Trace n, G.Legal (G.short K) x → G.Legal (G.short K) y →
      jump ((A.graph p).matrix t) (F ++ W) (A.left x) (A.left y) =
        -(t * (joins G (G.short K) x y).card)) ∧
    (∀ x y : G.Trace (n+1), G.Legal (G.short K) x → G.Legal (G.short K) y →
      jump ((A.graph p).matrix t) (D ++ U) (A.right x) (A.right y) =
        if G.rear x = G.front y then -t else 0) := by
  constructor
  · intro x y hx hy
    rw [forward a b (hx.mono h) (hy.mono h),retained_joins hK h hx hy]
  exact fun _ _ hx hy => backward a b (hx.mono h) (hy.mono h) t

end WilliamsSSE.Paper.Subdivision
end
