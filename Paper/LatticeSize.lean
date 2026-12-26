import Paper.LatticeInvariant

/-! # Strict descent along a nontrivial proper subgroup -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.LatticeCharacter
open Module Matrix LinearMap
variable {M H T E : Type} [AddCommGroup M] [AddCommGroup H] [AddCommGroup T] [AddCommGroup E]
  {n m k N l : ℕ}
variable {a : System M k} {b : System H k} {c : System T k}
  {f : M →ₗ[ℤ] H} {g : H →ₗ[ℤ] T}
variable {S : Submodule ℤ M} {D : Submodule ℤ H}

theorem smaller [Finite M] (t : S≠⊤) : Nat.card S < Nat.card M := by
  let _ := Fintype.ofFinite M
  let _ := Fintype.ofFinite S
  rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card]
  apply Fintype.card_lt_of_injective_not_surjective S.subtype Subtype.val_injective
  intro h
  apply t
  rw [← S.range_subtype]
  exact LinearMap.range_eq_top.mpr h

theorem factor_smaller [Finite M] (t : S≠⊥) : Nat.card (M ⧸ S) < Nat.card M := by
  let _ := Fintype.ofFinite M
  let _ := Fintype.ofFinite (M ⧸ S)
  rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card]
  apply Fintype.card_lt_of_surjective_not_injective S.mkQ S.mkQ_surjective
  intro h
  exact t (S.ker_mkQ.symm.trans (LinearMap.ker_eq_bot.mpr h))

end WilliamsSSE.Paper.LatticeCharacter
end
