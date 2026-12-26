import Paper.LimitArrows

/-!
# Corollary 14.1 for the actual column actions

The domain of the automorphism group is the ordered stationary colimit.
The image is specified by words, allowing the time shift as in Section 2.
-/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Stationary
open Williams Williams.Components
open WilliamsSSE.Signed (Mat)

variable {m n : ℕ} {A : Mat m m} {B : Mat n n}

def WordAction (e : D B ≃ₗ[ℤ] D A) : Prop :=
  ∃ (U : Mat m n) (a : ℕ), Action.Word A B U ∧ Models e.toLinearMap U a

theorem word_iff {e : D B ≃ₗ[ℤ] D A} {U : Mat m n} {a : ℕ}
    (u : Models e.toLinearMap U a) : WordAction e ↔ Realizes A B U := by
  constructor
  · rintro ⟨W,b,w,v⟩
    have hu := u.raise b
    have hv := v.raise a
    rw [Nat.add_comm b a] at hv
    obtain ⟨l,hl⟩ := eventual_matrix (A:=A) (U:=A^b * U) (V:=A^a * W)
      (0 + (a + b)) (fun x => (hu 0 x).symm.trans (hv 0 x))
    rw [← Matrix.mul_assoc,← Matrix.mul_assoc,← pow_add,← pow_add] at hl
    exact ⟨l+b,by rw [hl]; exact (Action.Word.delay A _).join w⟩
  · rintro ⟨b,w⟩
    exact ⟨_,_,w,u.raise b⟩

theorem literal {e : D B ≃ₗ[ℤ] D A} {U : Mat m n} {a : ℕ}
    (u : Models e.toLinearMap U a) (h : A*U=U*B) :
    WordAction e ↔ ∃ b : ℕ, Action.Word A B (U*B^b) := by
  rw [word_iff u]
  exact exists_congr fun b => by rw [Components.commute h]

theorem action_realized (x : Actions A B) : WordAction (equiv x) ↔ realized x := by
  obtain ⟨u,rfl⟩ := cases_action x
  exact word_iff (e:=equiv (action u)) u.models

/-- All least periods from two on suffice, even if there is no fixed point. -/
theorem all_ordered_realized (ha : PrimitiveGraph A) (hb : PrimitiveGraph B)
    (t : SG.Tail A 1) (e : D B ≃ₗ[ℤ] D A) (he : Ordered e) : WordAction e := by
  obtain ⟨u,hu⟩ := he.representative
  exact (word_iff hu).mpr (all_periods ha hb u.lag t)

def automorphisms (A : Mat m m) : Subgroup (D A ≃ₗ[ℤ] D A) where
  carrier := {e | Ordered e}
  one_mem' := ⟨fun _ => rfl,fun _ => Iff.rfl⟩
  mul_mem' := fun hx hy => Ordered.join hx hy
  inv_mem' := fun hx => Ordered.inv hx

def realizeEquiv (A : Mat m m) : Actions A A ≃* automorphisms A :=
  MulEquiv.ofBijective
    (MonoidHom.mk' (fun x : Actions A A => (⟨equiv x,ordered_equiv x⟩ : automorphisms A))
      (fun x y => Subtype.ext (LinearEquiv.toLinearMap_injective (linear_comp x y))))
    (by
      constructor
      · intro x y h
        exact linear_injective (congrArg (fun f : automorphisms A => f.val.toLinearMap) h)
      · rintro ⟨e,h⟩
        obtain ⟨x,he,_⟩ := (corresponds e).mp h
        exact ⟨x,Subtype.ext he⟩)

theorem finite_character (A : Mat m m) (ha : PrimitiveGraph A) :
    ∃ N : ℕ, ∀ x : Actions A A, x ∈ (character A N).ker ↔ realized x := by
  let : Nonempty (Fin m) := ha.1
  rcases Growth.dichotomy ha with ⟨_,e⟩|⟨p,hp,hd⟩
  · refine ⟨0,fun x => ⟨fun _ => trivial_iff e x,fun h => ?_⟩⟩
    obtain ⟨u,rfl⟩ := cases_action x
    change valueRep 0 u = 0
    exact (QuotientAddGroup.eq_zero_iff _).mpr (SG.necessary h (chosen_spec 0 u))
  · exact ⟨32*p*p,ker_iff ha (fun d _ h => Growth.exists_period hd hp d h.le)⟩

/-- For the group of ordered stationary automorphisms the subgroup
of word actions is normal with finite abelian quotient. -/
theorem image_quotient (ha : PrimitiveGraph A) :
    ∃ H : Subgroup (automorphisms A), ∃ _ : H.Normal,
      (∀ x, x ∈ H ↔ WordAction x.val) ∧ Finite (automorphisms A ⧸ H) ∧
        ∀ x y : automorphisms A ⧸ H, x*y = y*x := by
  obtain ⟨N,hN⟩ := finite_character A ha
  let f := (character A N).comp (realizeEquiv A).symm.toMonoidHom
  let e := QuotientGroup.quotientKerEquivRange f
  refine ⟨f.ker,inferInstance,?_,Finite.of_injective e e.injective,?_⟩
  · intro x
    obtain ⟨y,rfl⟩ := (realizeEquiv A).surjective x
    change (realizeEquiv A).symm ((realizeEquiv A) y) ∈ (character A N).ker ↔
        WordAction (equiv y)
    rw [MulEquiv.symm_apply_apply,hN,action_realized]
  · intro x y
    apply e.injective
    rw [map_mul,map_mul,mul_comm]

end WilliamsSSE.Paper.Stationary
end
