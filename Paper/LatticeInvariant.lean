import Paper.LatticeActions
import Paper.LatticeExact

/-! # Invariant subgroups, restrictions and quotients -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.LatticeCharacter
open Module Matrix LinearMap
variable {M H T E : Type} [AddCommGroup M] [AddCommGroup H] [AddCommGroup T] [AddCommGroup E]
  {n m k N l : ℕ}
variable {a : System M k} {b : System H k} {c : System T k}
  {f : M →ₗ[ℤ] H} {g : H →ₗ[ℤ] T}
variable {S : Submodule ℤ M} {D : Submodule ℤ H}

structure Invariant (a : System M k) (S : Submodule ℤ M) : Prop where
  time : ∀ ⦃x⦄, x ∈ S → a.A x ∈ S
  up : ∀ ⦃x⦄, x ∈ S → a.U x ∈ S
  down : ∀ ⦃x⦄, x ∈ S → a.V x ∈ S

def Simple (a : System M k) := ∀ S, Invariant a S → S=⊥ ∨ S=⊤

namespace Invariant

def rest (h : Invariant a S) : System S k :=
  a.from_injection S.subtype Subtype.val_injective (a.A.restrict h.time)
    (a.U.restrict h.up) (a.V.restrict h.down) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)

def factor (h : Invariant a S) : System (M ⧸ S) k :=
  a.from_surjection S.mkQ S.mkQ_surjective (S.mapQ S a.A h.time)
    (S.mapQ S a.U h.up) (S.mapQ S a.V h.down) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)

theorem into (h : Invariant a S) : Carries h.rest a S.subtype :=
  ⟨fun _ => rfl,fun _ => rfl,fun _ => rfl⟩

theorem out (h : Invariant a S) : Carries a h.factor S.mkQ :=
  ⟨fun _ => rfl,fun _ => rfl,fun _ => rfl⟩

theorem preimage (h : Invariant b D) (v : Carries a b f) : Invariant a (D.comap f) := by
  constructor
  · intro x t
    rw [Submodule.mem_comap,v.time]
    exact h.time t
  · intro x t
    rw [Submodule.mem_comap,v.up]
    exact h.up t
  intro x t
  rw [Submodule.mem_comap,v.down]
  exact h.down t

end Invariant

theorem restriction_sequence (S : Submodule ℤ M) : Sequence S.subtype S.mkQ := by
  refine ⟨Subtype.val_injective,S.mkQ_surjective,?_⟩
  intro y
  rw [Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero]
  exact ⟨fun h => ⟨⟨y,h⟩,rfl⟩,by rintro ⟨x,rfl⟩; exact x.property⟩

end WilliamsSSE.Paper.LatticeCharacter
end
