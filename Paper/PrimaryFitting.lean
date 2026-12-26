import Paper.PrimaryExact

/-! # Exact decomposition into a generalized kernel and a complementary image -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Primary
open Module LinearMap
variable {K M H T : Type} [Field K]
  [AddCommGroup M] [Module K M] [AddCommGroup H] [Module K H]
  [AddCommGroup T] [Module K T]
  {A U : End K M} {B V : End K H} {C W : End K T}
  {f : M →ₗ[K] H} {g : H →ₗ[K] T}

def space (A : End K M) := LinearMap.ker (A^finrank K M)

theorem along (p : ∀ x, f (A x)=B (f x)) (n : ℕ) (x : M) :
    f ((A^n) x)=(B^n) (f x) := by
  induction n with
  | zero => rw [pow_zero,pow_zero];rfl
  | succ n ih =>
    rw [pow_succ',pow_succ',Module.End.mul_apply,Module.End.mul_apply,p,ih]

theorem killed [FiniteDimensional K M] {x : M} {n : ℕ} (h : (A^n) x=0) : x ∈ space A :=
  Module.End.ker_pow_le_ker_pow_finrank A n (LinearMap.mem_ker.mpr h)

theorem vanishes {x : M} (p : x ∈ space A) : (A^finrank K M) x=0 := p

theorem apart [FiniteDimensional K M] (A : End K M) (n : ℕ) (t : finrank K M ≤ n)
    {x : M} (p : x ∈ space A) (q : x ∈ LinearMap.range (A^n)) : x=0 := by
  obtain ⟨y,rfl⟩ := q
  have r : (A^(finrank K M+n)) y=0 := by
    rw [pow_add,Module.End.mul_apply]
    exact vanishes p
  have e : y ∈ LinearMap.ker (A^n) := by
    rw [Module.End.ker_pow_eq_ker_pow_finrank_of_le t]
    exact killed r
  exact e

theorem fitting [FiniteDimensional K M] (A : End K M) :
    IsCompl (space A) (LinearMap.range (A^finrank K M)) := by
  apply (Submodule.isCompl_iff_disjoint _ _ _).mpr
  · exact Submodule.disjoint_def.mpr fun x p q => apart A _ le_rfl p q
  rw [space,add_comm,LinearMap.finrank_range_add_finrank_ker]

theorem decompose [FiniteDimensional K M] (A : End K M) (x : M) :
    ∃ y ∈ space A, ∃ z, y+(A^finrank K M) z=x := by
  have g : x ∈ space A ⊔ LinearMap.range (A^finrank K M) := by
    rw [(fitting A).sup_eq_top];exact Submodule.mem_top
  obtain ⟨y,p,_,⟨z,rfl⟩,r⟩ := Submodule.mem_sup.mp g
  exact ⟨y,p,z,r⟩

end WilliamsSSE.Paper.Primary
end
