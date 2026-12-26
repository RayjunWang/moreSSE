import Paper.Decoration

/-! # Time shifts with their natural labels -/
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

private def leftPairs (A : Mat m m) : Packing A 1 A := fun i j =>
  Equiv.ofBijective (fun x => ⟨i,⟨0,by simp⟩,x⟩)
    (by
      apply (Fintype.bijective_iff_injective_and_card _).mpr
      refine ⟨fun x y e => ?_,by
        simp only [Parts,Fintype.card_sigma,Fintype.card_prod,Fintype.card_fin]
        simp [Matrix.one_apply]⟩
      exact Fin.ext (congrArg (fun z : Parts (1 : Mat m m) A i j => z.2.2.val) e))

private def rightPairs (A : Mat m m) : Packing A A 1 := fun i j =>
  Equiv.ofBijective (fun x => ⟨j,x,⟨0,by simp⟩⟩)
    (by
      apply (Fintype.bijective_iff_injective_and_card _).mpr
      refine ⟨fun x y e => ?_,by
        simp only [Parts,Fintype.card_sigma,Fintype.card_prod,Fintype.card_fin]
        simp [Matrix.one_apply]⟩
      exact Fin.ext (congrArg (fun z : Parts A (1 : Mat m m) i j => z.2.1.val) e))

theorem left_pivot (A : Mat m m) (x : Point d A) :
    (leftPairs A).pivot (rightPairs A) x = x := by
  apply (rightPairs A).read_inj
  rw [Packing.pivot_read]
  rfl

theorem right_pivot (A : Mat m m) (x : Point d A) :
    (rightPairs A).pivot (leftPairs A) x = turn x 1 := by
  simpa only [left_pivot] using (leftPairs A).twice (rightPairs A) x

theorem Raw.zero (A : Mat m m) : Raw A A 1 (stay A) := by
  have e : change (leftPairs A) (rightPairs A) = stay A :=
    move_ext (fun _ _ _ => left_pivot A _)
  rw [← e]
  exact .step _ _

theorem Raw.tick (A : Mat m m) : Raw A A A (clock A 1) := by
  have e : change (rightPairs A) (leftPairs A) = clock A 1 := by
    apply move_ext
    intro d _ x
    rw [clock_apply,Int.cast_one]
    exact right_pivot _ _
  rw [← e]
  exact .step _ _

theorem Raw.power (A : Mat m m) (k : ℕ) : Raw A A (A^k) (clock A k) := by
  induction k with
  | zero => rw [pow_zero,Nat.cast_zero,clock_zero]; exact .zero _
  | succ k ih => rw [pow_succ,Nat.cast_succ,clock_add]; exact ih.join (.tick _)

theorem clock_price (A : Mat m m) (k N : ℕ) :
    (SG.plan N).price (clock A k) = k • Stationary.timeValue A N := by
  have h := (Raw.power A k).price N
  rw [ints_pow] at h
  exact Signed.unique h (Stationary.time_power A N k)

theorem Raw.back (w : Raw A B U u) :
    ∃ (k : ℕ) (Q : Mat n m) (v : Moves B A), Raw B A Q v ∧ Q * U = B ^ k ∧
      thenMove v u = clock B k := by
  induction w with
  | @step m n A B P Q p q =>
    refine ⟨1,Q,_,.step q p,by rw [pow_one,product q],?_⟩
    apply move_ext
    intro d _ x
    rw [clock_apply,Nat.cast_one,Int.cast_one]
    exact q.twice p x
  | @join m n r A B C U V u v w g ih ig =>
    obtain ⟨a,P,x,hp,p,h⟩ := ih
    obtain ⟨b,Q,y,hq,q,t⟩ := ig
    refine ⟨a+b,Q*P,_,hq.join hp,?_,?_⟩
    · rw [Matrix.mul_assoc,← Matrix.mul_assoc P,p,← Matrix.mul_assoc Q,← hq.word.comm_pow,
        Matrix.mul_assoc,q,← pow_add]
    apply move_ext
    intro d _ z
    rw [then_apply,then_apply,then_apply,← then_apply x u,h,clock_apply,
      ← (v d).comm,← then_apply y v,t,clock_apply,turn_add,clock_apply,
      Nat.cast_add,Int.cast_add,add_comm]

theorem transport (p : Packing A P Q) (q : Packing B Q P) (x : Point d A) (i : Fin d) :
    0 < P (x.val i).1 (((change p q d).functor x).val i).1 ∧
    0 < Q (((change p q d).functor x).val i).1 (x.val (i+1)).1 :=
  ⟨Nat.zero_lt_of_lt (p.split x i).2.1.isLt,Nat.zero_lt_of_lt (p.split x i).2.2.isLt⟩

end WilliamsSSE.Paper.Decoration
end
