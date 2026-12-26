import Paper.WordPair

/-! # The four equations in Section 1 for the actual returned word -/
set_option autoImplicit false
namespace WilliamsSSE.Paper.Words

/-- Reading a word multiplies its first rectangles from left to right and
its second rectangles from right to left. This includes the two identities
for an empty word. -/
def Reads (A B : Square) (w : Word) (z : Pair A.1 B.1) : Prop :=
  z ∈ inspect B.2 w A.2 ∧
  A.2 * z.1 = z.1 * B.2 ∧ z.2 * A.2 = B.2 * z.2 ∧
  z.1 * z.2 = A.2 ^ w.length ∧ z.2 * z.1 = B.2 ^ w.length

theorem products_iff (A B : Square) (w : Word) :
    ValidWord A B w ↔ ∃! z, Reads A B w z := by
  constructor
  · intro h
    obtain ⟨z,e⟩ := unique_pair h
    have p : z ∈ inspect B.2 w A.2 := by rw [e]; exact Finset.mem_singleton_self _
    have g := (inspect_ok p).2.lag
    refine ⟨z,⟨p,g.left,g.right.symm,g.first,g.last⟩,?_⟩
    intro y hy
    have m := hy.1
    rw [e] at m
    exact Finset.mem_singleton.mp m
  rintro ⟨z,hz,_⟩
  exact (inspect_ok hz.1).1

theorem checked_products (p : Checks.Input) (w : Word) :
    Checks.accepts p w = true ↔ ∃! z, Reads (decode p.1) (decode p.2) w z :=
  (Checks.accepts_iff p w).trans (products_iff _ _ _)

theorem positive_lag (A B : Square) (w : Word) (h : ValidWord A B w) :
    AtLag A B (max 1 w.length) := by
  cases w with
  | nil =>
    change A = B at h
    subst B
    exact ⟨1,A.2,by simp⟩
  | cons a w =>
    obtain ⟨z,hz,_⟩ := (products_iff A B _).mp h
    rw [max_eq_right (by simp)]
    exact ⟨z.1,z.2,hz.2⟩

theorem checked_solver :
    Primrec₂ Checks.accepts ∧
    ∃ solve : Code × Code → Option Word, Computable solve ∧ ∀ p,
      ((solve p).isSome = true ↔ SSE (decode p.1) (decode p.2)) ∧
      ∀ w, solve p = some w → Checks.accepts p w = true ∧
        ∃! z, Reads (decode p.1) (decode p.2) w z := by
  obtain ⟨s,c,k⟩ := strongShiftEquivalence_decidable
  refine ⟨Checks.accepts_prim,s,c,fun p => ⟨(k p).1,?_⟩⟩
  intro w e
  have h := (k p).2 w e
  exact ⟨(Checks.accepts_iff p w).mpr h,(products_iff _ _ _).mp h⟩

end WilliamsSSE.Paper.Words
