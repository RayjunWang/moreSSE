import Paper.ProtectedFamily

/-! # Adding exactly one new orbit at the next period -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Protected
open Williams Williams.Components Signed Periods Streams
open Matrix Function Finset
open Classical
variable {m n p d b k a i j r s w L u t : ℕ}
variable {A : Mat m m} {x y z : Seq m}
open Williams.Restriction.Windows (Same Repeats)
variable {F G : Finset (Seq m)} {N K e : ℕ}

theorem short_eq (u : 0 < period x) (v : 0 < period y)
    (e : period x + period y ≤ w) (g : Same w x y) : x=y :=
  Restriction.Windows.overlap u v (repeats (isPeriodicPt_minimalPeriod _ _))
    (repeats (isPeriodicPt_minimalPeriod _ _)) (fun i h => g i (h.trans_le e))

theorem first (h : e+e ≤ w) : Family A e w e (seed A e) := by
  refine ⟨fun _ a => seed_iff.mp a,?_,Subset.rfl,fun d u v => (u.not_ge v).elim,?_,by omega⟩
  · intro x a
    obtain ⟨p,q,r⟩ := seed_iff.mp a
    have z : period (shift x) = period x := per_shift q 1
    exact seed_iff.mpr ⟨valid_shift p 1,z.symm ▸ q,by omega⟩
  intro x a y b s
  obtain ⟨_,u,k⟩ := seed_iff.mp a
  obtain ⟨_,v,l⟩ := seed_iff.mp b
  exact short_eq u v (by omega) s

theorem Family.add (c : Family A e w n F) (a : OK A x) (p : period x=n+1)
    (d : ∀ y ∈ phases x (n+1), ∀ z ∈ phases x (n+1), Same w y z → y=z)
    (q : ∀ y ∈ phases x (n+1), ∀ z ∈ F, Same w y z → y=z) :
    Family A e w (n+1) (F ∪ phases x (n+1)) := by
  have u (y : Seq m) (h : y ∈ phases x (n+1)) : OK A y ∧ period y = n+1 := by
    obtain ⟨i,rfl⟩ := phase_iff.mp h
    exact ⟨valid_shift a _,(per_shift (by omega) _).trans p⟩
  refine ⟨?_,?_,c.covers.trans subset_union_left,?_,?_,?_⟩
  · intro y h
    rcases mem_union.mp h with h|h
    · exact ⟨(c.members _ h).1,(c.members _ h).2.1,(c.members _ h).2.2.trans (Nat.le_succ _)⟩
    exact ⟨(u y h).1,by rw [(u y h).2]; omega, (u y h).2.le⟩
  · intro y h
    exact mem_union.mpr ((mem_union.mp h).imp (c.closed _) (shift_phase p))
  · intro j l r
    by_cases e : j=n+1
    · subst j
      refine ⟨x,p,fun y => ⟨?_,fun h => ⟨mem_union_right F h,(u y h).2⟩⟩⟩
      rintro ⟨h,z⟩
      rcases mem_union.mp h with h|h
      · have := (c.members _ h).2.2
        omega
      exact h
    obtain ⟨z,t,g⟩ := c.one j l (by omega)
    refine ⟨z,t,fun y => ?_⟩
    rw [← g y,mem_union]
    constructor
    · rintro ⟨h|h,r⟩
      · exact ⟨h,r⟩
      have := (u y h).2
      omega
    exact fun h => ⟨.inl h.1,h.2⟩
  · intro y h z t b
    rcases mem_union.mp h with i|i <;> rcases mem_union.mp t with j|j
    · exact c.distinct _ i _ j b
    · exact (q _ j _ i (fun k l => (b k l).symm)).symm
    · exact q _ i _ j b
    exact d _ i _ j b
  have f : (phases x (n+1)).card ≤ n+1 := by
    refine card_image_le.trans ?_
    simp
  exact (card_union_le _ _).trans (by nlinarith [c.small])

end WilliamsSSE.Paper.Protected
end
