import Paper.ProtectedUnique

/-! # Return paths sharing an initial vertex -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Protected
open Williams Williams.Components Signed Periods Streams
open Matrix Function Finset
open Classical
variable {m n p d b k a i j r s w L u t : ℕ}
variable {A : Mat m m} {x y z : Seq m}
open Williams.Restriction.Windows (Same Repeats)

structure Segment (A : Mat m m) (p : ℕ) (i j : Fin m) (x : Seq m) : Prop where
  src : (x 0).1=i
  dst : (x p).1=j
  ok : ∀ n < p, (x n).2 < A (x n).1 (x (n+1)).1

theorem segment_of_power {i j : Fin m} (g : (A^p) i j ≠ 0) :
    ∃ x, Segment A p i j x := by
  induction p generalizing i with
  | zero =>
    have e : i=j := by
      by_contra t
      rw [pow_zero,Matrix.one_apply_ne t] at g
      exact g rfl
    exact ⟨fun _ => (i,0),rfl,e,fun n h => (Nat.not_lt_zero _ h).elim⟩
  | succ p ih =>
    rw [add_comm p 1] at g
    obtain ⟨k,e,f⟩ := path_split g
    rw [pow_one] at e
    obtain ⟨y,z⟩ := ih f
    let x : Seq m := fun n => Nat.casesOn n (i,0) y
    refine ⟨x,rfl,z.dst,?_⟩
    rintro (_|n) h
    · change 0 < A i (y 0).1
      rw [z.src]
      exact Nat.pos_of_ne_zero e
    exact z.ok n (Nat.lt_of_succ_lt_succ h)

structure Binary (A : Mat m m) (p : ℕ) where
  base : Fin m
  step : Bool → Seq m
  legal : ∀ z, Segment A p base base (step z)
  sep : ∀ i j, Same p (step i) (step j) → i=j

theorem choices [Nonempty (Fin m)] (h : Growth.Double A p) (hp : 0 < p) :
    Nonempty (Binary A p) := by
  let _ : NeZero p := ⟨hp.ne'⟩
  let f : Point p A → Fin m := fun z => (seq z 0).1
  have l : Fintype.card (Fin m) < Fintype.card (Point p A) := by
    rw [point_card,Matrix.trace]
    have v : (∑ _ : Fin m, (1:ℕ)) < ∑ i, (A^p) i i :=
      sum_lt_sum_of_nonempty univ_nonempty fun i _ => h i i
    simpa using v
  have g : ¬Injective f := fun e => l.not_ge (Fintype.card_le_of_injective f e)
  have k : ∃ x y, f x = f y ∧ x ≠ y := by
    by_contra! e
    exact g (fun _ _ => e _ _)
  obtain ⟨x,y,u,v⟩ := k
  let z (b : Bool) := if b then y else x
  have w (b : Bool) : f (z b) = f x := by cases b <;> simp [z,u]
  refine ⟨f x,fun b => seq (z b),?_,?_⟩
  · intro b
    refine ⟨w b,?_,fun n _ => Streams.good _ n⟩
    have r := repeats (Streams.periodic (z b)) 0
    rw [zero_add] at r
    rw [r]
    exact w b
  intro i j e
  have t : z i = z j := by
    refine Subtype.ext (funext fun a => ?_)
    exact (at_val _ a).symm.trans ((e a.val a.isLt).trans (at_val _ a))
  cases i <;> cases j
  · rfl
  · exact (v t).elim
  · exact (v t.symm).elim
  · rfl

end WilliamsSSE.Paper.Protected
end
