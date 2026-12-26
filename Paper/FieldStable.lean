import Paper.FieldSystem

/-! # Passing a nonsingular time system to its simple factors -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.LatticeCharacter
open Module LinearMap Polynomial
variable {M H T K : Type} [AddCommGroup M] [Module ℚ M]
  [AddCommGroup H] [Module ℚ H] [AddCommGroup T] [Module ℚ T]
  {n k N : ℕ} {s : System M k} {b : System H k} {c : System T k}
  {f : M →ₗ[ℚ] H} {g : H →ₗ[ℚ] T} {S : Submodule ℚ M} {v : SG.Vector N}

theorem Stable.first_inj (p : Stable s S) (h : Function.Injective s.A) :
    Function.Injective p.first.A :=
  fun _ _ w => Subtype.ext (h (congrArg Subtype.val w))

theorem Stable.last_inj [FiniteDimensional ℚ M] (p : Stable s S) (h : Function.Injective s.A) :
    Function.Injective p.last.A := by
  have q : Function.Surjective s.time := LinearMap.surjective_of_injective h
  apply Module.End.injective_of_surjective (f:=p.last.time)
  intro x
  obtain ⟨y,rfl⟩ := S.mkQ_surjective x
  obtain ⟨z,rfl⟩ := q y
  exact ⟨S.mkQ z,rfl⟩

theorem ker_stable {A Y : End ℚ M} (h : Commute A Y) {x : M}
    (p : x ∈ LinearMap.ker A) : Y x ∈ LinearMap.ker A := by
  rw [LinearMap.mem_ker] at p ⊢
  rw [← Module.End.mul_apply,h.eq,Module.End.mul_apply,p,map_zero]

theorem Atom.regular (h : Atom s) : Regular s.time := by
  intro p e
  have w : Stable s (LinearMap.ker (aeval s.time p)) :=
    ⟨fun _ => ker_stable (polynomial_commutes (Commute.refl s.time) p),
      fun _ => ker_stable (polynomial_commutes s.commute_up p),
      fun _ => ker_stable (polynomial_commutes s.commute_down p)⟩
  rcases h _ w with u|u
  · exact LinearMap.ker_eq_bot.mp u
  exact (e (LinearMap.ker_eq_top.mp u)).elim

theorem rational_free (M : Type) [AddCommGroup M] [Module ℚ M] : Module.IsTorsionFree ℤ M :=
  Module.IsTorsionFree.trans ℚ

theorem Stable.measured (w : Stable s S) (hn : 0<N)
    (p : Measured s N v) :
    ∃ x y, Measured w.first N x ∧ Measured w.last N y ∧ v=x+y :=
  have : Module.IsTorsionFree ℤ (M ⧸ S) := rational_free _
  p.split hn (forget_exact (sub_exact S)) w.incl w.out

end WilliamsSSE.Paper.LatticeCharacter
end
