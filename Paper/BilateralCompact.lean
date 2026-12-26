import Paper.BilateralWindow

/-!
# Compactness gives a common window on the entire two-sided shift
-/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Conjugacy
open scoped Classical
variable {G H K : Graph} {m n a b : ℕ}
variable [TopologicalSpace G.V] [DiscreteTopology G.V]
variable [TopologicalSpace H.V] [DiscreteTopology H.V]
open Topology Filter

theorem closed_path (G : Graph) [TopologicalSpace G.V] [DiscreteTopology G.V] :
    IsClosed {x : ℤ → G.V | ∀ i, G.edge (x i) (x (i+1))} := by
  let B : Set (G.V × G.V) := {p | G.edge p.1 p.2}
  have hi (i : ℤ) : Continuous (fun x : ℤ → G.V => x i) := continuous_apply i
  rw [Set.ofPred_forall]
  exact isClosed_iInter fun i =>
    (isClosed_discrete B).preimage ((hi i).prodMk (hi (i+1)))

theorem compact_path (G : Graph) [TopologicalSpace G.V] [DiscreteTopology G.V] :
    CompactSpace G.X :=
  isCompact_iff_compactSpace.mp (closed_path G).isCompact

theorem closed_window (p : ℕ) : IsClosed {w : G.X × G.X | Window p p w.1 w.2} := by
  have h (i : ℤ) : IsClosed {w : G.X × G.X | w.1.val i = w.2.val i} :=
    (isClosed_discrete {q : G.V × G.V | q.1 = q.2}).preimage
      (((coordinate i).comp continuous_fst).prodMk ((coordinate i).comp continuous_snd))
  unfold Window
  simp only [Set.ofPred_forall]
  exact isClosed_iInter fun i => isClosed_iInter fun _ => isClosed_iInter fun _ => h i

theorem reads_of_continuous (C : Code G H) (h : Continuous C.e) :
    ∃ k, C.Reads k k := by
  let : CompactSpace G.X := compact_path G
  let bad : Set (G.X × G.X) := {w | (C.e w.1).val 0 ≠ (C.e w.2).val 0}
  have hb : IsClosed bad := by
    have hq := (coordinate 0).comp h
    exact (isClosed_discrete {q : H.V × H.V | q.1 ≠ q.2}).preimage
      ((hq.comp continuous_fst).prodMk (hq.comp continuous_snd))
  let t (j : ℕ) := {w : G.X × G.X | Window j j w.1 w.2} ∩ bad
  have ht (i : ℕ) : IsClosed (t i) := (closed_window i).inter hb
  have hd (i : ℕ) : t (i+1) ⊆ t i := by
    intro w hw
    exact ⟨fun j a b => hw.1 j (by omega) (by omega),hw.2⟩
  by_contra hn
  have hp (i : ℕ) : (t i).Nonempty := by
    by_contra h0
    refine hn ⟨i, ?_⟩
    intro x y e
    by_contra r
    exact h0 ⟨(x,y),e,r⟩
  obtain ⟨w,hw⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    t hd hp (ht 0).isCompact ht
  have he : w.1 = w.2 := by
    apply Subtype.ext
    funext i
    exact (Set.mem_iInter.mp hw i.natAbs).1 i (by omega) (by omega)
  exact (Set.mem_iInter.mp hw 0).2 (congrArg (fun x => (C.e x).val 0) he)

end WilliamsSSE.Paper.Conjugacy
end
