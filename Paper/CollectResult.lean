import Paper.CollectAlgorithm

/-! # The exact domain and output of central word evaluation -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.CentralWord
open Williams Williams.Restriction Williams.Restriction.Stable Williams.Restriction.Truncation

theorem rejects (N : ℕ) (w : Script) :
    solver (N,w) = none ↔ N = 0 ∨ project (run N w) ≠ 1 := by
  by_cases hp : good (N,w)
  · obtain ⟨h,e⟩ := (good_iff N w).mp hp
    simp [solver,answer,hp,h.ne',e]
  have q : N = 0 ∨ project (run N w) ≠ 1 := by
    by_cases h : N = 0
    · exact Or.inl h
    exact Or.inr fun e => hp ((good_iff N w).mpr ⟨Nat.pos_of_ne_zero h,e⟩)
  simp only [solver,answer,if_neg hp,iff_true_intro q]

theorem computes {N : ℕ} (h : 0 < N) (w : Script) (e : project (run N w) = 1)
    (z : List ℕ) :
    solver (N,w) = some z ↔
      ∃ v : SG.Vector N, digits v = z ∧
        (Layers.encode h (Cycles.weighted v)).val = strip (aug h) (run N w) := by
  let x := vector N (guess (index (N,w))).1
  obtain ⟨s,t⟩ := selected h e
  constructor
  · intro v
    exact ⟨x,Option.some.inj (s.symm.trans v),t⟩
  rintro ⟨v,rfl,r⟩
  have u : Cycles.weighted x = Cycles.weighted v :=
    (Layers.encode_bijective h).1 (Subtype.ext (t.trans r.symm))
  rw [Cycles.weight_sign,Cycles.weight_sign,neg_inj] at u
  exact s.trans (congrArg (fun y => some (digits y)) u)

/-- A single machine works at all positive truncations. On success
the coordinate in slot i is taken in Fin (i + 1) and multiplies h_(i+1). -/
theorem calculation :
    Computable solver ∧
    (∀ N w, solver (N,w) = none ↔ N = 0 ∨ project (run N w) ≠ 1) ∧
    ∀ N (h : 0 < N) (w : Script), project (run N w) = 1 →
      ∃! v : SG.Vector N, solver (N,w) = some (digits v) ∧
        (Layers.encode h (Cycles.weighted v)).val = strip (aug h) (run N w) := by
  refine ⟨solver_computable,rejects,?_⟩
  intro N h w e
  let v := vector N (guess (index (N,w))).1
  have a := selected h e
  refine ⟨v,a,?_⟩
  intro z q
  exact digits_injective (Option.some.inj (q.1.symm.trans a.1))

end WilliamsSSE.Paper.CentralWord
end
