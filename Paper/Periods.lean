import SSE

/-!
# The all-periods criterion and two-state primitive graphs

A lag pair represents the stationary action without a choice of bases.
Realization includes the prescribed forward rectangle up to a time power.
-/
set_option autoImplicit false
namespace WilliamsSSE.Paper
open Williams Williams.Components Signed Periods

variable {m n d k N : ℕ} {A : Mat m m} {B : Mat n n} {U : Mat m n} {V : Mat n m}

/-- The sign-gyration test, at any cutoff above the missing periods.
The signed representative can be chosen arbitrarily. -/
theorem vector_criterion (ha : PrimitiveGraph A) (hb : PrimitiveGraph B)
    (w : Lag A B U V k) (t : SG.Tail A N) (a : SG.Vector N) (v : SG.WordCost N A B U a) :
    Realizes A B U ↔ a ∈ SG.group A N := by
  refine ⟨fun h => SG.necessary h v, fun h => ?_⟩
  apply SG.reduction Timing.primitive_realization ha hb w
  rw [SG.cutoff w t,SG.agrees_iff w]
  intro b u
  rw [← QuotientAddGroup.eq_zero_iff, SG.invariant u v]
  exact (QuotientAddGroup.eq_zero_iff _).mpr h

theorem realizes_agrees (ha : PrimitiveGraph A) (hb : PrimitiveGraph B)
    (w : Lag A B U V k) (t : SG.Tail A N) :
    Realizes A B U ↔ SG.Agrees N A B U :=
  ⟨fun h => (SG.cutoff w t).mp (SG.compatible h),
    fun h => SG.reduction Timing.primitive_realization ha hb w ((SG.cutoff w t).mpr h)⟩

/-- Corollary 14.1, first assertion. No period-one assumption is needed. -/
theorem all_periods (ha : PrimitiveGraph A) (hb : PrimitiveGraph B)
    (w : Lag A B U V k) (t : SG.Tail A 1) : Realizes A B U := by
  apply (realizes_agrees ha hb w t).mpr
  rw [SG.agrees_iff w]
  intro a _
  have h : a = 0 := by
    funext i
    fin_cases i
    exact Subsingleton.elim (α:=Fin 1) _ _
  exact h ▸ (SG.group A 1).zero_mem

theorem realizes_sse (h : Realizes A B U) : SSE ⟨m,A⟩ ⟨n,B⟩ := by
  obtain ⟨_,w⟩ := h
  exact finite_word w (Equiv.refl _) (Equiv.refl _)

theorem all_periods_iff (ha : PrimitiveGraph A) (hb : PrimitiveGraph B)
    (t : SG.Tail A 1) :
    SSE ⟨m,A⟩ ⟨n,B⟩ ↔ ShiftEquivalent ⟨m,A⟩ ⟨n,B⟩ := by
  refine ⟨sse_implies_shiftEquivalent _ _,fun h => ?_⟩
  obtain ⟨_,_,w⟩ := h
  obtain ⟨_,_,w⟩ := (lag_iff _ _ _).mp w
  exact realizes_sse (all_periods ha hb w t)

/-- One distinguished label among the parallel loops. -/
theorem double_loop (i : Fin m) (h : 2 ≤ A i i) : SG.Tail A 0 := by
  intro d _ _
  let x : Signal d m := fun j => (i, if j = 0 then 1 else 0)
  have a : Fits A x := by
    intro j
    simp only [x]
    split <;> omega
  have b : Full x := by
    intro j hj
    by_contra hne
    have e := congrArg Prod.snd (hj 0)
    simp [x,hne] at e
  exact Nat.card_pos_iff.mpr ⟨⟨⟨⟨x,a⟩,b⟩⟩,inferInstance⟩

/-- A single visit to j with the remaining times spent at i. -/
theorem excursion (i j : Fin m) (hne : i ≠ j) (h : 0 < A i i)
    (u : 0 < A i j) (v : 0 < A j i) : SG.Tail A 1 := by
  intro d _ hd
  have h1 : (1 : Fin d) ≠ 0 := by
    obtain _|_|d := d
    · omega
    · omega
    · exact fun e => by have := congrArg Fin.val e; simp at this
  let x : Signal d m := fun a => (if a = 0 then j else i,0)
  have a : Fits A x := by
    intro b
    by_cases hb : b = 0
    · simpa [x,hb,h1] using v
    · by_cases hc : b+1 = 0
      · simpa [x,hb,hc] using u
      · simpa [x,hb,hc] using h
  have b : Full x := by
    intro t ht
    by_contra hne'
    have e := congrArg Prod.fst (ht 0)
    exact hne (by simpa [x,hne'] using e)
  exact Nat.card_pos_iff.mpr ⟨⟨⟨⟨x,a⟩,b⟩⟩,inferInstance⟩

section Two

variable {X : Mat 2 2}

private theorem no_cross (a : X 0 1 = 0) (n : ℕ) : (X ^ n) 0 1 = 0 := by
  induction n with
  | zero => simp
  | succ n ih => simp [pow_succ,Matrix.mul_apply,Fin.sum_univ_two,a,ih]

private theorem no_return (a : X 1 0 = 0) (n : ℕ) : (X ^ n) 1 0 = 0 := by
  induction n with
  | zero => simp
  | succ n ih => simp [pow_succ,Matrix.mul_apply,Fin.sum_univ_two,a,ih]

private theorem no_loop (a : X 0 0 = 0) (b : X 1 1 = 0) (n : ℕ) :
    (X ^ n) 0 0 = 0 ∨ (X ^ n) 0 1 = 0 := by
  induction n with
  | zero => right; simp
  | succ n ih =>
    rcases ih with h|h
    · right; simp [pow_succ,Matrix.mul_apply,Fin.sum_univ_two,b,h]
    · left; simp [pow_succ,Matrix.mul_apply,Fin.sum_univ_two,a,h]

theorem two_tail (ha : PrimitiveGraph X) : SG.Tail X 1 := by
  obtain ⟨_,n,_,hn⟩ := ha
  have h01 : 0 < X 0 1 := Nat.pos_of_ne_zero fun h => hn 0 1 (no_cross h n)
  have h10 : 0 < X 1 0 := Nat.pos_of_ne_zero fun h => hn 1 0 (no_return h n)
  by_cases h : X 0 0 = 0
  · have h11 : 0 < X 1 1 := Nat.pos_of_ne_zero fun h' =>
      (no_loop h h' n).elim (hn 0 0) (hn 0 1)
    exact excursion 1 0 (by decide) h11 h10 h01
  · exact excursion 0 1 (by decide) (Nat.pos_of_ne_zero h) h01 h10

/-- Corollary 14.5, with no restriction on the size of the other matrix. -/
theorem two_state (ha : PrimitiveGraph X) (hb : PrimitiveGraph B) :
    SSE ⟨2,X⟩ ⟨n,B⟩ ↔ ShiftEquivalent ⟨2,X⟩ ⟨n,B⟩ :=
  all_periods_iff ha hb (two_tail ha)

end Two
end WilliamsSSE.Paper
