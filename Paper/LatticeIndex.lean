import Paper.LatticeVanishing
import Paper.LatticeSize
import Paper.LatticeRefine

/-! # Invariance under arbitrary finite-index equivariant inclusions -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.LatticeCharacter
open Module Matrix LinearMap
variable {M H T E : Type} [AddCommGroup M] [AddCommGroup H] [AddCommGroup T] [AddCommGroup E]
  {n m k N l : ℕ}
variable {a : System M k} {b : System H k} {c : System T k}
  {f : M →ₗ[ℤ] H} {g : H →ₗ[ℤ] T}

theorem finite_steps (hk : 0 < k) (hn : 0 < N) (n : ℕ) :
    ∀ {M H T : Type} [AddCommGroup M] [AddCommGroup H] [AddCommGroup T]
      [Module.Free ℤ M] [Module.Finite ℤ M] [Module.Free ℤ H] [Module.Finite ℤ H]
      [Finite T] {a : System M k} {b : System H k} {c : System T k}
      {f : M →ₗ[ℤ] H} {g : H →ₗ[ℤ] T},
      Nat.card T < n → Sequence f g → Carries a b f → Carries b c g →
      b.character N=a.character N := by
  induction n with
  | zero =>
    intro M H T _ _ _ _ _ _ _ _ a b c f g h
    exact (Nat.not_lt_zero _ h).elim
  | succ n ih =>
    intro M H T _ _ _ _ _ _ _ _ a b c f g h s u v
    by_cases t : Simple c
    · exact simple_factor hk hn s u v t
    unfold Simple at t
    push Not at t
    obtain ⟨S,w,a₀,b₀⟩ := t
    have p : Nat.card S < n := lt_of_lt_of_le (smaller b₀) (Nat.le_of_lt_succ h)
    have ft : Finite (T ⧸ S) := Finite.of_surjective S.mkQ S.mkQ_surjective
    have q : Nat.card (T ⧸ S) < n := lt_of_lt_of_le (factor_smaller a₀) (Nat.le_of_lt_succ h)
    exact (ih q (s.outer S) (w.preimage v).into (v.trans w.out)).trans
      (ih p (s.inner S) (part_carries s w u v) (restrict_carries w v))

theorem finite_index [Module.Free ℤ M] [Module.Finite ℤ M] [Module.Free ℤ H] [Module.Finite ℤ H]
    [Finite T] (hk : 0 < k) (hn : 0 < N) (s : Sequence f g) (u : Carries a b f)
    (v : Carries b c g) : b.character N=a.character N :=
  finite_steps hk hn (Nat.card T+1) (Nat.lt_succ_self _) s u v

end WilliamsSSE.Paper.LatticeCharacter
end
