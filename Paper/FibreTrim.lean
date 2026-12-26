import Paper.FibreShrink

/-! # Descent from equal reductions without a principal kernel -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Fibre
open Williams Williams.Restriction Williams.Restriction.Stable Matrix
open Williams.Congruence (Displays extend)
open Williams.Stability (pad)
open Williams.Depth (Word)
universe u
variable {R S : Type*} [CommRing R] [CommRing S]
  {n : Type u} [Fintype n] [DecidableEq n] {l : n ↪ ℕ}
  {z w : St R} {A B : Matrix n n R}
variable (φ : R →+* S)

variable [IsNoetherianRing R]

theorem trim (hd : ringKrullDim R ≤ 2) {v : St (dbl φ)} {D : Finset ℕ}
    (h : Transfer.Compatible.{u} (RingHom.id (dbl φ)) v D) (J : Finset ℕ)
    (sz : 4 ≤ Fintype.card n)
    (ha : Displays l (push (fst φ) v) A) (hb : Displays l (push (snd φ) v) B)
    (cover : ∀ i ∈ D, i ∈ J ∨ ∃ j, l j = i) : Realizes φ A B := by
  induction J using Finset.induction_on generalizing n with
  | empty =>
    obtain ⟨X,d,p,_⟩ := h l (fun i hi => (cover i hi).resolve_left (by simp))
    obtain ⟨_,q⟩ := Transfer.change_ring (fst φ) d
    obtain ⟨_,r⟩ := Transfer.change_ring (snd φ) d
    exact ⟨X,p,q.unique ha,r.unique hb⟩
  | @insert i J hi ih =>
    by_cases o : ∃ j, l j = i
    · refine ih sz ha hb ?_
      intro k hk
      by_cases ki : k = i
      · exact Or.inr (ki.symm ▸ o)
      · exact (cover k hk).imp_left (fun m => (Finset.mem_insert.mp m).resolve_left ki)
    · have fresh : ∀ j, l j ≠ i := fun j e => o ⟨j,e⟩
      apply shrink φ hd sz
      refine ih (by rw [Fintype.card_sum]; omega) (ha.pad i fresh) (hb.pad i fresh) ?_
      intro k hk
      rcases cover k hk with h'|⟨j,rfl⟩
      · rcases Finset.mem_insert.mp h' with rfl|m
        · exact Or.inr ⟨.inr (),rfl⟩
        · exact Or.inl m
      · exact Or.inr ⟨.inl j,rfl⟩


theorem descend (hd : ringKrullDim R ≤ 2) (sz : 4 ≤ Fintype.card n)
    (onto : Function.Surjective φ) (ha : Displays l z A) (hb : Displays l w B)
    (eq : push φ z = push φ w) : Realizes φ A B := by
  obtain ⟨v,rfl,rfl⟩ := lift_pair φ onto eq
  obtain ⟨D,h⟩ := Transfer.supports.{u} (RingHom.id (dbl φ)) v
  exact trim φ hd h D sz ha hb (fun _ t => Or.inl t)

end WilliamsSSE.Paper.Fibre
end
