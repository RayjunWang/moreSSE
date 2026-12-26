import Paper.PrivateCount

/-! # The product in the reverse order is the overlap indicator -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Subdivision
open Williams Williams.Restriction Williams.Restriction.Windows Williams.Restriction.Chains
open scoped Classical

variable {V E : Type} {n K d i j : ℕ}

variable {G : Weighted V E} {p : E → Prop} {A : Names G n}
  {D U F W : List ℕ} {R : Type} [CommRing R]

theorem count_overlap (a : Parts G p K A.left D U)
    {x y : G.Trace (n+1)} (hx : G.Legal p x) (hy : G.Legal p y) :
    dot (D ++ U) (fun k => ((A.graph p).count (A.right x) k : R))
      (fun k => ((A.graph p).count k (A.right y) : R)) =
      if G.rear x = G.front y then (1:R) else 0 := by
  rw [dot,← List.sum_toFinset _ a.nodup]
  have m := (a.all _).mpr ⟨G.rear x,hx.rear,rfl⟩
  rw [Finset.sum_eq_single_of_mem _ (List.mem_toFinset.mpr m)]
  · rw [Network.count,Network.count,A.back,A.out]
    by_cases e : G.rear x = G.front y
    · simp [hx,hy,e]
    simp [hx,hy,e,Ne.symm e]
  intro k hk ne
  obtain ⟨z,_,rfl⟩ := (a.all k).mp (List.mem_toFinset.mp hk)
  have h : G.rear x ≠ z := fun h => ne (congrArg A.left h.symm)
  rw [Network.count,A.back,if_neg (fun w => h w.2)]
  simp

theorem backward (a : Parts G p K A.left D U) (b : Parts G p K A.right F W)
    {x y : G.Trace (n+1)} (hx : G.Legal p x) (hy : G.Legal p y) (t : R) :
    jump ((A.graph p).matrix t) (D ++ U) (A.right x) (A.right y) =
      if G.rear x = G.front y then -t else 0 := by
  have r := alternates a b
  have m := (b.all _).mpr ⟨x,hx,rfl⟩
  have l := (b.all _).mpr ⟨y,hy,rfl⟩
  rw [Network.jump_two t (show 1+0=1 by decide) r.back r.out _ m _ l,Network.two,
    count_overlap a hx hy]
  split <;> simp

end WilliamsSSE.Paper.Subdivision
end
