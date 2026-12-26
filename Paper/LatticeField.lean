import Paper.LatticePowers

/-! # A finite simple quotient with nonzero time -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.LatticeCharacter
open Module Matrix LinearMap
variable {M H T E : Type} [AddCommGroup M] [AddCommGroup H] [AddCommGroup T] [AddCommGroup E]
  {n m k N l : ℕ}
variable {a : System M k} {b : System H k} {c : System T k}
  {f : M →ₗ[ℤ] H} {g : H →ₗ[ℤ] T}

open scoped IsMulCommutative in
theorem Simple.powers [Finite M] [Nontrivial M] (s : Simple a) (hk : 0 < k) (na : a.A≠0) :
    (∃ p : ℕ, p.Prime ∧ ∀ m : M, p • m=0) ∧
      ∃ (C : End ℤ M) (i j l : ℕ), j+l=i*k ∧ C^i=a.A ∧ C^j=a.U ∧ C^l=a.V := by
  let R := Algebra.adjoin ℤ (letters a)
  let _ : CommRing R := by
    have := Algebra.isMulCommutative_adjoin ℤ (letters_commute a)
    exact inferInstanceAs (CommRing (Algebra.adjoin ℤ (letters a)))
  let f : R →+* End ℤ M := R.val.toRingHom
  have h : Function.Injective f := Subtype.val_injective
  let x : R := ⟨a.A,Algebra.subset_adjoin (by simp [letters])⟩
  let y : R := ⟨a.U,Algebra.subset_adjoin (by simp [letters])⟩
  let z : R := ⟨a.V,Algebra.subset_adjoin (by simp [letters])⟩
  have nf : NoZeroDivisors R := s.domain f h x y z rfl rfl rfl
  have un : Nontrivial R := ⟨x,0,fun e => na (show f x=0 by rw [e,map_zero])⟩
  have fd : IsDomain R := NoZeroDivisors.to_isDomain R
  have t : Finite (End ℤ M) := Finite.of_injective
    (fun v : End ℤ M => (v : M → M)) DFunLike.coe_injective
  have fq : Finite R := Finite.of_injective f h
  exact powers_of_algebra hk na f h x y z rfl rfl rfl

end WilliamsSSE.Paper.LatticeCharacter
end
