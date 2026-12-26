import Paper.BilateralRealization

/-!
# The actual finite subsystem of paths of least period at most N
-/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Conjugacy
open WilliamsSSE.Periods
open WilliamsSSE.Signed (Mat)
open scoped Classical Fin.CommRing Fin.NatCast
open WilliamsSSE.Orbits
variable {m n r N : ℕ} {A : Mat m m} {B : Mat n n} {C : Mat r r}

/-- A positive return no later than the cutoff. -/
abbrev ShortPaths (N : ℕ) (A : Mat m m) :=
  {x : (edgeGraph A).X // ∃ d : ℕ, 0 < d ∧ d ≤ N ∧ shift x d = x}

theorem LeastPeriod.unique {G : Graph} {x : G.X} {d e : ℕ}
    (h : LeastPeriod x d) (g : LeastPeriod x e) : d = e :=
  le_antisymm (h.2.2 _ g.1 g.2.1) (g.2.2 _ h.1 h.2.1)

def includePhase (i : Fin N) (x : Exact (i.val+1) A) : ShortPaths N A :=
  ⟨(exactEquiv A (i.val+1) x).val,i.val+1,Nat.succ_pos _,i.isLt,periodic_fixed x.val⟩

theorem include_least (i : Fin N) (x : Exact (i.val+1) A) :
    LeastPeriod (includePhase i x).val (i.val+1) := (exactEquiv A _ x).property

theorem include_inj (i : Fin N) :
    Function.Injective (@includePhase m N A i) :=
  fun _ _ h => by
    have e := congrArg Subtype.val h
    exact (exactEquiv A _).injective (Subtype.ext e)

theorem has_phase (x : ShortPaths N A) :
    ∃ i : Fin N, ∃ a : Exact (i.val+1) A, includePhase i a = x := by
  have hx : ∃ d : ℕ, 0 < d ∧ shift x.val d = x.val := by
    obtain ⟨d,p,_,e⟩ := x.property
    exact ⟨d,p,e⟩
  have h : LeastPeriod x.val (Nat.find hx) :=
    ⟨(Nat.find_spec hx).1,(Nat.find_spec hx).2,
      fun _ p e => Nat.find_min' hx ⟨p,e⟩⟩
  have l : Nat.find hx ≤ N := by
    obtain ⟨d,p,u,e⟩ := x.property
    exact (h.2.2 d p e).trans u
  let i : Fin N := ⟨Nat.find hx-1,by have := h.1; omega⟩
  have g : i.val+1 = Nat.find hx := Nat.sub_add_cancel h.1
  let p : {y : (edgeGraph A).X // LeastPeriod y (i.val+1)} :=
    ⟨x.val,by rw [g]; exact h⟩
  have e := congrArg Subtype.val ((exactEquiv A _).apply_symm_apply p)
  exact ⟨i,(exactEquiv A _).symm p,Subtype.ext e⟩

def assemblePhases (N : ℕ) (A : Mat m m) :
    (Σ i : Fin N, Exact (i.val+1) A) ≃ ShortPaths N A :=
  Equiv.ofBijective (fun z => includePhase z.1 z.2) (by
    constructor
    · rintro ⟨i,x⟩ ⟨j,y⟩ e
      change includePhase i x = includePhase j y at e
      have hi := include_least i x
      rw [e] at hi
      have a : i = j := Fin.ext (Nat.succ.inj (hi.unique (include_least j y)))
      subst j
      exact congrArg (Sigma.mk i) (include_inj i e)
    intro t
    obtain ⟨i,a,rfl⟩ := has_phase t
    exact ⟨⟨i,a⟩,rfl⟩)

theorem short_finite (N : ℕ) (A : Mat m m) : Finite (ShortPaths N A) :=
  Finite.of_equiv _ (assemblePhases N A)

end WilliamsSSE.Paper.Conjugacy
end
