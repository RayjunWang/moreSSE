import Paper.SignedVector

/-!
# Decorated words and finite periodic data

Each step selects two bijections between parallel edge labels and pairs
of half edges.  The action simultaneously records all periods, using
the same choices at every length.
-/

set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Decoration
open Williams Williams.PositiveDelay WilliamsSSE.Periods WilliamsSSE.Orbits
open WilliamsSSE.Signed (Mat Chain)
open Matrix
variable {a b c d m n r N : ℕ} [NeZero d]
  {A : Mat m m} {B : Mat n n} {C : Mat r r} {P : Mat m n} {Q : Mat n m}
  {U : Mat m n} {V : Mat n r} {u : Moves A B} {v : Moves B C}

open scoped Fin.CommRing Fin.NatCast

def stay (A : Mat m m) : Moves A A := fun _ => ⟨Equiv.refl _,fun _ _ => rfl⟩

def inverse (u : Moves A B) : Moves B A := fun d => by
  refine ⟨(u d).functor.symm,fun x i => ?_⟩
  apply (u d).functor.injective
  rw [← (u d).comm,Equiv.apply_symm_apply,Equiv.apply_symm_apply]

def clock (A : Mat m m) (t : ℤ) : Moves A A := fun _ =>
  ⟨⟨fun x => turn x t,fun x => turn x (-t),fun x => by
      simp only [turn_add,add_neg_cancel,turn_zero],
    fun x => by simp only [turn_add,neg_add_cancel,turn_zero]⟩,
   fun x s => by dsimp; rw [turn_add,turn_add,add_comm]⟩

def inspect (N : ℕ) (u : Moves A B) : Plan.Match N A B := fun i => (u (i.val+1)).iso

theorem inspect_price (N : ℕ) (u : Moves A B) :
    (SG.plan N).value (inspect N u) = (SG.plan N).price u := rfl

theorem inspect_comp (u : Moves A B) (v : Moves B C) (i : Fin N) :
    inspect N (thenMove u v) i = (inspect N u i).comp (inspect N v i) :=
  Transport.iso_comp _ _

theorem clock_apply (t : ℤ) (x : Point d A) :
    (clock A t d).functor x = turn x t := rfl

theorem then_apply (u : Moves A B) (v : Moves B C) (x : Point d A) :
    (thenMove u v d).functor x = (v d).functor ((u d).functor x) := rfl

theorem inverse_apply (u : Moves A B) (x : Point d B) :
    (inverse u d).functor x = (u d).functor.symm x := rfl

theorem clock_add (A : Mat m m) (j k : ℤ) :
    clock A (j+k) = thenMove (clock A j) (clock A k) := by
  apply move_ext
  intro d _ x
  rw [then_apply,clock_apply,clock_apply,clock_apply,turn_add,Int.cast_add]

theorem clock_zero (A : Mat m m) : clock A 0 = stay A := by
  apply move_ext
  intro d _ x
  rw [clock_apply,Int.cast_zero,turn_zero]
  rfl

theorem price_zero (A : Mat m m) (N : ℕ) : (SG.plan N).price (stay A) = 0 := by
  have h := (SG.plan N).comp (stay A) (stay A)
  have e : thenMove (stay A) (stay A) = stay A := by apply move_ext; intros; rfl
  rw [e] at h
  exact (add_right_cancel (h.symm.trans (zero_add _).symm))

inductive Raw : {m n : ℕ} → (A : Mat m m) → (B : Mat n n) → Mat m n → Moves A B → Prop
  | step {m n : ℕ} {A : Mat m m} {B : Mat n n} {P : Mat m n} {Q : Mat n m}
      (p : Packing A P Q) (q : Packing B Q P) : Raw A B P (change p q)
  | join {m n r : ℕ} {A : Mat m m} {B : Mat n n} {C : Mat r r}
      {U : Mat m n} {V : Mat n r} {u : Moves A B} {v : Moves B C} :
      Raw A B U u → Raw B C V v → Raw A C (U*V) (thenMove u v)

theorem product (p : Packing A P Q) : P*Q = A := by
  ext i j
  simpa [Parts,Fintype.card_sigma,Matrix.mul_apply] using (Fintype.card_congr (p i j)).symm

def packed (h : P*Q = A) : Packing A P Q := by rw [← h]; exact canonical P Q

theorem Raw.word (w : Raw A B U u) : Action.Word A B U := by
  induction w with
  | step p q => exact .step _ _ (product p) (product q)
  | join _ _ ih ig => exact ih.join ig

theorem Raw.price (w : Raw A B U u) (N : ℕ) :
    Chain (SG.rule N) (ints A) (ints B) (ints U) ((SG.plan N).price u) := by
  induction w with
  | @step m n A B P Q p q =>
    have h : (SG.plan N).price (change p q) = (SG.rule N).cost (ints P) (ints Q) := by
      rw [Plan.numbering (SG.neutral N),SG.natural,Plan.cost_eq]
    rw [h]
    exact .step (by rw [← ints_mul,product p]) (by rw [← ints_mul,product q])
  | join _ _ ih ig =>
    rw [ints_mul,Plan.comp]; exact ih.join ig

end WilliamsSSE.Paper.Decoration
end
