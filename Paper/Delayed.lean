import Paper.ClockAction

/-! # Correcting a temporal offset on both periodic and stationary data -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Decoration
open Williams Williams.PositiveDelay WilliamsSSE.Periods WilliamsSSE.Orbits
open WilliamsSSE.Signed (Mat Chain)
open Matrix
variable {a b c d m n r N : ℕ} [NeZero d]
  {A : Mat m m} {B : Mat n n} {C : Mat r r} {P : Mat m n} {Q : Mat n m}
  {U : Mat m n} {V : Mat n r} {u : Moves A B} {v : Moves B C}


def Delayed (A : Mat m m) (B : Mat n n) (a : ℕ) (U : Mat m n) (u : Moves A B) :=
  Raw A B U (thenMove u (clock B a))

theorem Raw.delayed (w : Raw A B U u) : Delayed A B 0 U u := by
  unfold Delayed
  rw [Nat.cast_zero,clock_zero]
  exact w

theorem Delayed.word (w : Delayed A B a U u) : Action.Word A B U := Raw.word w

theorem Delayed.join (w : Delayed A B a U u) (g : Delayed B C b V v) :
    Delayed A C (a+b) (U*V) (thenMove u v) := by
  have e : thenMove (thenMove u (clock B a)) (thenMove v (clock C b)) =
      thenMove (thenMove u v) (clock C (a+b : ℕ)) := by
    apply move_ext
    intro d _ x
    simp only [then_apply,clock_apply,← (v d).comm,turn_add,Nat.cast_add,Int.cast_add]
  unfold Delayed
  rw [← e]
  exact Raw.join w g

theorem Delayed.back (w : Delayed A B a U u) :
    ∃ (k : ℕ) (Q : Mat n m), Delayed B A k (B^a * Q) (inverse u) ∧ Q*U = B^k := by
  obtain ⟨k,Q,v,h,e,g⟩ := Raw.back w
  refine ⟨k,Q,?_,e⟩
  have f : thenMove (clock B a) v = thenMove (inverse u) (clock A k) := by
    apply move_ext
    intro d _ y
    apply (u d).functor.injective
    rw [then_apply,clock_apply,← (v d).comm,← (u d).comm,then_apply,clock_apply,
      ← (u d).comm,inverse_apply,Equiv.apply_symm_apply,← clock_apply,← then_apply]
    exact congrArg (fun z : Moves B B => (z d).functor y) g
  unfold Delayed
  rw [← f]
  exact (Raw.power B a).join h

theorem Delayed.vector (w : Delayed A B a U u) (N : ℕ)
    {F : Stationary.D B →ₗ[ℤ] Stationary.D A} (t : Stationary.Models F U a) :
    Stationary.VectorOf N F ((SG.plan N).value (inspect N u)) := by
  have h := Raw.price w N
  rw [Plan.comp,clock_price] at h
  refine ⟨_,_,_,t,h,?_⟩
  rw [inspect_price,Stationary.time_equal h,add_sub_cancel_right]

theorem realize_word (w : Action.Word A B U) (a : ℕ) :
    ∃ u, Delayed A B a U u := by
  suffices ∃ u, Raw A B U u by
    obtain ⟨u,h⟩ := this
    refine ⟨thenMove u (clock B (-a)),?_⟩
    unfold Delayed
    have v : thenMove (thenMove u (clock B (-a))) (clock B a) = u := by
      apply move_ext
      intro d _ x
      simp only [then_apply,clock_apply,turn_add,Int.cast_neg,neg_add_cancel,turn_zero]
    rw [v];exact h
  have z : ∀ {I J : Type} [Fintype I] [Fintype J] {X : Matrix I I ℕ}
      {Y : Matrix J J ℕ} {R : Matrix I J ℕ}, Action.Word X Y R →
      ∀ {m n : ℕ} (e : Fin m ≃ I) (f : Fin n ≃ J),
      ∃ u, Raw (X.submatrix e e) (Y.submatrix f f) (R.submatrix e f) u := by
    intro I J _ _ X Y R r
    induction r with
    | pair P Q =>
      intro m n e f
      exact ⟨_,.step (packed (submatrix_mul_equiv P Q e f e))
        (packed (submatrix_mul_equiv Q P f e f))⟩
    | @join I J K _ _ _ X Y Z P Q g h ih ig =>
      intro m n e f
      let j := (Fintype.equivFin J).symm
      obtain ⟨_,p⟩ := ih e j
      obtain ⟨_,q⟩ := ig j f
      rw [← submatrix_mul_equiv P Q e j f]
      exact ⟨_,p.join q⟩
  exact z w (Equiv.refl _) (Equiv.refl _)

end WilliamsSSE.Paper.Decoration
end
