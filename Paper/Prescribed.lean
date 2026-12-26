import Paper.IdentityAction

/-! # Mixing criterion with the whole short-period bijection specified -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Decoration
open Williams Williams.PositiveDelay WilliamsSSE.Periods WilliamsSSE.Orbits
open WilliamsSSE.Signed (Mat Chain)
open Matrix
variable {a b c d m n r N : ℕ} [NeZero d]
  {A : Mat m m} {B : Mat n n} {C : Mat r r} {P : Mat m n} {Q : Mat n m}
  {U : Mat m n} {V : Mat n r} {u : Moves A B} {v : Moves B C}
open Bridge Components Stationary
variable {e : D B ≃ₗ[ℤ] D A}

theorem ample_growth (ha : PrimitiveGraph A) (l : SG.Tail A N) :
    ∃ j, 0 < j ∧ Growth.Double A j := by
  rcases Growth.dichotomy ha with ⟨rfl,rfl⟩|h
  · have p := l (N+2) (by omega)
    have q : count (N+2) (1 : Mat 1 1) ≤ 1 := by
      rw [count,Nat.card_eq_fintype_card]
      have s := Fintype.card_le_of_injective
        (Subtype.val : Exact (N+2) (1 : Mat 1 1) → Point (N+2) (1 : Mat 1 1)) Subtype.val_injective
      rw [point_card,one_pow,Matrix.trace_one,Fintype.card_fin,Nat.cast_id] at s
      exact s
    rw [count_orbits] at p q
    have b := Nat.mul_le_mul_right (N+2) (Nat.pos_of_mul_pos_right p)
    omega
  exact h

theorem diff_cost {G : Type} [AddCommGroup G] (F : Plan G)
    (p q : Plan.Match F.limit A B) (h : F.value p = F.value q) :
    F.value (fun i => (p i).comp (q i).symm) = 0 := by
  rw [F.value_comp p (fun i => (q i).symm),F.value_inverse,h,add_neg_cancel]

theorem correct (ha : PrimitiveGraph A) (ta : SG.Tail A N) (q : Plan.Match N A B)
    (z : (SG.plan N).value q = (SG.plan N).value (inspect N u))
    (w : Delayed A B a U u) (t : Models e.toLinearMap U a) : Induces e q := by
  have : Nonempty (Fin m) := ha.1
  obtain ⟨b,P,v,h,c,y⟩ := inert_identity (ample_growth ha ta) ta _
    (diff_cost (SG.plan N) q (inspect N u) z)
  refine ⟨_,_,_,h.join w,Models.comp c t,?_⟩
  funext i
  rw [inspect_comp,y]
  have ext : ∀ (f g : Iso (W A i) (W B i)), f.e = g.e → f = g := by
    rintro ⟨l,r⟩ ⟨l',r'⟩ e
    dsimp only at e
    cases e
    rfl
  apply ext
  apply Equiv.ext
  intro x
  exact (inspect N u i).e.apply_symm_apply ((q i).e x)

theorem mixing_named (ha : PrimitiveGraph A) (hb : PrimitiveGraph B)
    (ta : SG.Tail A N) (h : Ordered e) (q : Plan.Match N A B) :
    Induces e q ↔ vector N (e:=e) h.1 = (SG.plan N).value q := by
  refine ⟨necessary h,fun z => ?_⟩
  have p : vector N (e:=e) h.1 ∈ SG.group A N := by
    erw [z]
    exact (SG.plan N).value_mem q
  obtain ⟨U,a,w,t⟩ := (signed_criterion ha hb ta h).mpr p
  obtain ⟨v,d⟩ := realize_word w a
  exact correct ha ta q (z.symm.trans
    (vector_unique (vector_spec N (e:=e) h.1) (d.vector N t))) d t

end WilliamsSSE.Paper.Decoration
end
