import Paper.TransferData

/-! # Removing the unused support in both projections -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Transfer
open Williams Williams.Restriction Williams.Restriction.Stable Williams.Congruence
open Williams.Congruence.Slots Matrix
universe u
variable {R S : Type*} [CommRing R] [CommRing S]
  {n : Type u} [Fintype n] [DecidableEq n] {l : n ↪ ℕ}
  {z w : St R} {A B : Matrix n n R} {W : St S}

omit [DecidableEq n] in
theorem unpad {i : ℕ} {hi : ∀ x, l x ≠ i}
    (ha : Displays (extend l i hi) z (Stability.pad A)) : Displays l z A := by
  constructor
  · intro f
    funext j
    have e := congrFun (ha.named f) (.inl j)
    simpa [extend_left,extend_right,Stability.pad,Matrix.mulVec,dotProduct,
      Fintype.sum_sum_type] using e
  intro k hk f
  by_cases e : k=i
  · subst k
    have g := congrFun (ha.named f) (.inr ())
    simpa [extend_left,extend_right,Stability.pad,Matrix.mulVec,dotProduct,
      Fintype.sum_sum_type] using g
  exact ha.other k (by rintro (j|⟨⟩); exact hk j; exact Ne.symm e) f

theorem pad_map (φ : R →+* S) (A : Matrix n n R) :
    φ.mapMatrix (Stability.pad A) = Stability.pad (φ.mapMatrix A) := by
  ext i j
  change φ (Stability.pad A i j) = _
  rcases i with i|⟨⟩ <;> rcases j with j|⟨⟩ <;> simp [Stability.pad]

theorem trim {φ : R →+* S} {D : Finset ℕ} (h : Compatible.{u} φ z D) (J : Finset ℕ)
    (ha : Displays l z A) (cover : ∀ i ∈ D, i ∈ J ∨ ∃ j, l j = i) :
    A.det = 1 ∧ Displays l (push φ z) (φ.mapMatrix A) := by
  induction J using Finset.induction_on generalizing n with
  | empty =>
    obtain ⟨C,hc,p,hf⟩ := h l (fun i hi => (cover i hi).resolve_left (by simp))
    rw [ha.unique hc]
    exact ⟨Congruence.determinant p,hf⟩
  | @insert i J hi ih =>
    by_cases o : ∃ j, l j = i
    · refine ih ha ?_
      intro k hk
      by_cases ki : k = i
      · exact Or.inr (ki.symm ▸ o)
      · exact (cover k hk).imp_left (fun m => (Finset.mem_insert.mp m).resolve_left ki)
    · have fresh : ∀ j, l j ≠ i := fun j e => o ⟨j,e⟩
      have b : (Stability.pad A).det = 1 ∧
          Displays (extend l i fresh) (push φ z) (φ.mapMatrix (Stability.pad A)) := by
        refine ih (ha.pad i fresh) ?_
        intro k hk
        rcases cover k hk with h'|⟨j,rfl⟩
        · rcases Finset.mem_insert.mp h' with rfl|m
          · exact Or.inr ⟨.inr (),rfl⟩
          · exact Or.inl m
        · exact Or.inr ⟨.inl j,rfl⟩
      rw [pad_map] at b
      refine ⟨?_,unpad b.2⟩
      simpa [Stability.pad,det_fromBlocks_zero₂₁] using b.1

theorem change_ring (φ : R →+* S) (ha : Displays l z A) :
    A.det = 1 ∧ Displays l (push φ z) (φ.mapMatrix A) := by
  obtain ⟨D,h⟩ := supports.{u} φ z
  exact trim h D ha (fun _ hi => Or.inl hi)

end WilliamsSSE.Paper.Transfer
end
