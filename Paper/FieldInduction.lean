import Paper.FieldSimple

/-! # Induction over rational invariant subspaces -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.LatticeCharacter
open Module LinearMap Polynomial
variable {M H T K : Type} [AddCommGroup M] [Module ℚ M]
  [AddCommGroup H] [Module ℚ H] [AddCommGroup T] [Module ℚ T]
  {n k N : ℕ} {s : System M k} {b : System H k} {c : System T k}
  {f : M →ₗ[ℚ] H} {g : H →ₗ[ℚ] T} {S : Submodule ℚ M} {v : SG.Vector N}
variable {ι : Type} [Fintype ι] [FiniteDimensional ℚ M]
variable {L : ι → Place}

theorem smaller_right (p : S≠⊥) : finrank ℚ (M ⧸ S)<finrank ℚ M := by
  have l := Submodule.finrank_lt_finrank_of_lt (bot_lt_iff_ne_bot.mpr p)
  have r := Submodule.finrank_quotient_add_finrank S
  omega

theorem determinant_induction (L : ι → Place) (hn : 0<N) (k n : ℕ) :
    ∀ {M : Type} [AddCommGroup M] [Module ℚ M] [FiniteDimensional ℚ M]
      {s : System M k} {v : SG.Vector N}, finrank ℚ M=n →
        Covers L s.time → Function.Injective s.A → Measured s N v → Formula L s v := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro M _ _ _ s v t l e p
    subst n
    rcases subsingleton_or_nontrivial M with r|r
    · exact Formula.trivial hn p (Subsingleton.elim _ _)
    by_cases d : Atom s
    · exact Formula.atom hn l p e d
    unfold Atom at d
    push Not at d
    obtain ⟨S,h,z,w⟩ := d
    obtain ⟨x,y,q,r,b⟩ := h.measured hn p
    exact Formula.join hn h b
      (ih _ (Submodule.finrank_lt w) rfl (l.dvd h.first_dvd) (h.first_inj e) q)
      (ih _ (smaller_right z) rfl (l.dvd h.last_dvd) (h.last_inj e) r)

theorem Measured.formula (hn : 0<N) (l : Covers L s.time)
    (e : Function.Injective s.A) (p : Measured s N v) : Formula L s v :=
  determinant_induction L hn k _ rfl l e p

end WilliamsSSE.Paper.LatticeCharacter
end
