import Paper.LatticeClear

/-! # The usual full-span condition over the rationals -/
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

variable [Module ℚ M]

theorem clear_rat (q : ℚ) (x : M) : (q.den:ℤ) • (q • x)=q.num • x := by
  have h : q * (q.den:ℚ) = q.num := by
    exact (div_eq_iff (by exact_mod_cast q.den_ne_zero : (q.den:ℚ)≠0)).mp (Rat.num_div_den q) |>.symm
  rw [← Int.cast_smul_eq_zsmul ℚ,← Int.cast_smul_eq_zsmul ℚ q.num,Int.cast_natCast,
    smul_smul,mul_comm,h]

def hull (S : Submodule ℤ M) : Submodule ℚ M where
  carrier := {x | ∃ d : ℤ, d≠0 ∧ d • x ∈ S}
  zero_mem' := ⟨1,one_ne_zero,by rw [smul_zero];exact S.zero_mem⟩
  add_mem' := by
    rintro x y ⟨d,i,h⟩ ⟨e,j,r⟩
    refine ⟨d*e,mul_ne_zero i j,?_⟩
    rw [smul_add,mul_smul d e y,mul_comm d e,mul_smul]
    exact S.add_mem (S.smul_mem _ h) (S.smul_mem _ r)
  smul_mem' := by
    rintro q x ⟨d,i,h⟩
    refine ⟨d*(q.den:ℤ),mul_ne_zero i (by exact_mod_cast q.den_ne_zero),?_⟩
    rw [mul_smul,clear_rat,smul_comm]
    exact S.smul_mem _ h

theorem hull_span (S : Submodule ℤ M) : hull S=Submodule.span ℚ (S : Set M) := by
  apply le_antisymm
  · rintro x ⟨d,i,h⟩
    have r : d • x ∈ Submodule.span ℚ (S : Set M) := Submodule.subset_span h
    rw [← Int.cast_smul_eq_zsmul ℚ] at r
    have t := (Submodule.span ℚ (S : Set M)).smul_mem (d:ℚ)⁻¹ r
    rwa [inv_smul_smul₀ (by exact_mod_cast i : (d:ℚ)≠0)] at t
  apply Submodule.span_le.mpr
  exact fun x h => ⟨1,one_ne_zero,by rw [one_smul];exact h⟩

theorem full_iff (S : Submodule ℤ M) : Full S.subtype ↔ Submodule.span ℚ (S : Set M) = ⊤ := by
  rw [← hull_span,Submodule.eq_top_iff',Full,S.range_subtype]
  rfl

end WilliamsSSE.Paper.LatticeCharacter
end
