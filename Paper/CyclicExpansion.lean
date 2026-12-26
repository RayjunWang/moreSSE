import Paper.CycleFormula

/-! # The unique Dennis–Stein expansion with coefficients in finite slots -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Cycles
open Williams Williams.Restriction Williams.Restriction.Stable
open Williams.Restriction.Truncation Williams.Layer
open scoped Fin.NatCast Fin.CommRing
variable {N M j : ℕ}

/-- Slot zero has coefficient in Fin 1. The other slots correspond
to h₂ through h_N in the paper. -/
def weighted (v : SG.Vector N) : SG.Vector N :=
  ∑ i : Fin N, (v i).val • generator N (i.val+1)

theorem weight_sign (v : SG.Vector N) : weighted v = -v := by
  have piece (i : Fin N) : (v i).val • generator N (i.val+1) =
      -SG.rotation N (i.val+1) (v i) := by
    rw [generator, smul_neg, ← map_nsmul, nsmul_one, Fin.cast_val_eq_self]
  unfold weighted
  simp_rw [piece]
  rw [Finset.sum_neg_distrib]
  apply congrArg Neg.neg
  funext k
  rw [Finset.sum_apply, Finset.sum_eq_single k]
  · simp [SG.rotation, SG.transfer]
  · intro i _ ne
    exact dif_neg (show i.val+1 ≠ k.val+1 from fun e => ne (Fin.ext (Nat.succ.inj e)))
  exact fun h => (h (Finset.mem_univ _)).elim

/-- Every central class with trivial augmentation has exactly one expansion.
The two-index word for each nontrivial term is given by in_symbols. -/
theorem normal_form (h : 0 < N) (z : Layers.relativeGroup N h) :
    ∃! v : SG.Vector N, Layers.encode h (weighted v) = z := by
  obtain ⟨w, rfl⟩ := (Layers.encode_bijective h).2 z
  refine ⟨-w, ?_, ?_⟩
  · exact congrArg (Layers.encode h) ((weight_sign (-w)).trans (neg_neg w))
  intro v hv
  rw [weight_sign] at hv
  have e := (Layers.encode_bijective h).1 hv
  rw [← e, neg_neg]

theorem symbol_order (h : 0 < N) (p : 0 < j) (b : j+1 ≤ N) :
    orderOf (Layers.encode h (generator N (j+1))).val = j+1 := by
  have r : (Layers.encode h (generator N (j+1))).val = (rot N j)⁻¹ := by
    rw [in_symbols h j p, Symbols.rotation_symbol N j p, inv_inv]
  rw [r, orderOf_inv, Layers.rotation_order p b]

theorem project_generator (h : 0 < M) (t : M ≤ N) (d : ℕ) [NeZero d] :
    push (downgrade t) (Layers.encode (h.trans_le t) (generator N d)).val =
      (Layers.encode h (generator M d)).val := by
  rw [Layers.truncate h, generator, generator, map_neg, SG.project_rotation]

end WilliamsSSE.Paper.Cycles
end
