import Paper.XiCompanion

/-! # Integral coefficients for simple factors -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.LatticeCharacter
open Module LinearMap Polynomial
variable {K M H : Type} [Field K] [AddCommGroup M] [AddCommGroup H]
  {n m k N : ℕ} {v : SG.Vector N} {s : System M k} {r : System H k}
variable [Module K M] {u : End K M} {E : Type} [Field E] [Algebra K E]

variable [FiniteDimensional K M] [Nontrivial M]

omit [Nontrivial M] in
theorem integral_coeff (z : IsIntegral ℤ u) (i : ℕ) :
    IsIntegral ℤ ((minpoly K u).coeff i) :=
  Polynomial.isIntegral_coeff_of_dvd _ _ (minpoly.monic z)
    (minpoly.monic (LinearMap.isIntegral u)) (minpoly.dvd_map_of_isScalarTower ℤ K u) i

theorem NoSubspace.based (p : NoSubspace u) (z : IsIntegral ℤ u) : Based u := by
  obtain ⟨L,_,_,b,e,t,r⟩ := p.power
  let V := b.basis.map e
  have q (i j : Fin b.dim) : LinearMap.toMatrix V V u i j =
      if j.val+1=b.dim then -((minpoly K u).coeff i.val)
      else if i.val=j.val+1 then 1 else 0 := by
    rw [show V=b.basis.map e from rfl,transfer_power b e r,b.leftMulMatrix,Matrix.of_apply,
      b.minpolyGen_eq,t]
  have w : 0<b.dim := by
    rw [← b.natDegree_minpoly,t]
    exact minpoly.natDegree_pos (LinearMap.isIntegral u)
  obtain ⟨x,h⟩ := companion_almost w (LinearMap.toMatrix V V u)
    (fun i j a => by rw [q,if_neg a])
  apply based_of_integral _ h
  intro i j
  rw [q]
  split
  · exact (integral_coeff z i.val).neg
  split
  · exact isIntegral_one
  exact isIntegral_zero

end WilliamsSSE.Paper.LatticeCharacter
end
