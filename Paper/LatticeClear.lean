import Paper.LatticeDelayed

/-! # Clearing a full lattice at one common power of time -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.LatticeCharacter
open Module Matrix LinearMap
variable {M H T E : Type} [AddCommGroup M] [AddCommGroup H] [AddCommGroup T] [AddCommGroup E]
  {n m k N l : ℕ}
variable {a : System M k} {b : System H k} {c : System T k}
  {f : M →ₗ[ℤ] H} {g : H →ₗ[ℤ] T}
variable {v w x y : SG.Vector N}
variable {S : Submodule ℤ M} {A U : End ℤ M}

def Localized (A : End ℤ M) (S : Submodule ℤ M) : Set M :=
  {x | ∃ i : ℕ, (A^i) x ∈ S}

structure Admits (a : System M k) (S : Submodule ℤ M) : Prop where
  finite : S.FG
  full : Full S.subtype
  time : ∀ ⦃x⦄, x ∈ S → a.A x ∈ S
  up : Set.MapsTo a.U (Localized a.A S) (Localized a.A S)
  down : Set.MapsTo a.V (Localized a.A S) (Localized a.A S)

theorem later (h : ∀ ⦃x⦄, x ∈ S → A x ∈ S) {i j : ℕ} (a : i ≤ j) {x : M}
    (q : (A^i) x ∈ S) : (A^j) x ∈ S := by
  induction j, a using Nat.le_induction with
  | base => exact q
  | succ j _ ih =>
    rw [pow_succ',Module.End.mul_apply]
    exact h ih

theorem uniform (p : S.FG) (h : ∀ ⦃x⦄, x ∈ S → A x ∈ S)
    (t : Set.MapsTo U (Localized A S) (Localized A S)) :
    ∃ n : ℕ, ∀ j ≥ n, S ≤ S.comap (A^j * U) := by
  obtain ⟨m,b,r⟩ := Submodule.fg_iff_exists_fin_generating_family.mp p
  have q (i : Fin m) : ∃ n : ℕ, (A^n) (U (b i)) ∈ S := by
    apply t
    refine ⟨0,?_⟩
    rw [pow_zero,Module.End.one_apply,← r]
    exact Submodule.subset_span (Set.mem_range_self i)
  obtain ⟨d,z⟩ := Classical.axiomOfChoice q
  refine ⟨Finset.univ.sup d,fun j w => ?_⟩
  apply le_trans r.ge
  apply Submodule.span_le.mpr
  rintro _ ⟨i,rfl⟩
  exact later h (le_trans (Finset.le_sup (f:=d) (Finset.mem_univ i)) w) (z i)

theorem Admits.clear (h : Admits a S) : ∃ i : ℕ, Invariant (a.scale i) S := by
  obtain ⟨m,q⟩ := uniform h.finite h.time h.up
  obtain ⟨n,w⟩ := uniform h.finite h.time h.down
  exact ⟨m+n,h.time,fun _ s => q (m+n) (Nat.le_add_right m n) s,
    fun _ s => w (m+n) (Nat.le_add_left n m) s⟩

theorem Admits.delayed [Module.IsTorsionFree ℤ M] (h : Admits a S) (N : ℕ) :
    ∃ v, Delayed a N v := by
  have t : Module.Finite ℤ S := Module.Finite.iff_fg.mpr h.finite
  obtain ⟨i,x⟩ := h.clear
  exact ⟨_,Delayed.of_lattice x.into Subtype.val_injective h.full N⟩

end WilliamsSSE.Paper.LatticeCharacter
end
