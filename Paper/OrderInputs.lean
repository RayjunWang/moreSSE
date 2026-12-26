import Paper.OrderDenominators

/-! # The hypotheses of the finite graph algorithm from an order and an invertible denominator -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.OrderLocalization
open WilliamsSSE.Order Corner Module
variable {E : Type} [Ring E] [Algebra ℚ E] {Λ : Subring E} {z e f : E}
  {s d r n : ℕ} {o : Basis (Fin s) ℚ E}
  {b : Basis (Fin n) ℚ (part e)} {c : Basis (Fin n) ℚ (part f)}

theorem input (a : Central Λ z) (u : Forms.Integral Λ.toAddSubgroup o)
    (h : WilliamsSSE.Order.Perfect E) {y : E} (hy : z*y=1) :
    Input Λ z o (denom (o.repr y)) (height (table o)) := by
  refine ⟨h,a.mem,a.comm,denom_pos _,product o,1,_,clearing u y,?_⟩
  rw [mul_smul_comm,hy,pow_one]

theorem prepares [IsSemisimpleRing E] (a : Central Λ z)
    (u : Forms.Integral Λ.toAddSubgroup o) : ∃ d r, Input Λ z o d r := by
  let _ : FiniteDimensional ℚ E := Module.Finite.of_basis o
  obtain ⟨w,p⟩ := a.unit
  exact ⟨_,_,input a u Forms.perfect_of_semisimple (y:=w.inv) (p ▸ w.val_inv)⟩

theorem basis_for (u : Forms.Integral Λ.toAddSubgroup o)
    (h : finrank ℚ (part e) = n) (he : e ∈ Λ) (p : e*e=e) :
    ∃ b : Basis (Fin n) ℚ (part e), Data Λ o e b := by
  obtain ⟨b,w⟩ := Corner.basis h p he u (product o) (limited_auto o e)
  exact ⟨b,w.toData⟩

theorem test [IsSemisimpleRing E] (a : Central Λ z)
    (u : Forms.Integral Λ.toAddSubgroup o)
    (he : e ∈ Λ) (hf : f ∈ Λ) (p : e*e=e) (q : f*f=f)
    (h : finrank ℚ (part e) = finrank ℚ (part f)) :
    ∃ (n d r : ℕ) (b : Basis (Fin n) ℚ (part e)) (c : Basis (Fin n) ℚ (part f)),
      Input Λ z o d r ∧ Data Λ o e b ∧ Data Λ o f c ∧
      (Address.choose (Address.reduce d (Local.coeff o z)) d r (model o c) (model o b) = true ↔
      Nonempty (summand (ringAt a) e ≃ₗ[ringAt a] summand (ringAt a) f)) := by
  obtain ⟨d,r,g⟩ := prepares a u
  obtain ⟨b,w⟩ := basis_for u h he p
  obtain ⟨c,v⟩ := basis_for u rfl hf q
  exact ⟨_,d,r,b,c,g,w,v,decision a g w v⟩

end WilliamsSSE.Paper.OrderLocalization
end
