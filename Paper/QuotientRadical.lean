import Paper.QuotientSized

/-! # The nilpotence exponent, comparison of ranks and the quotient ring -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.StableOrder
open WilliamsSSE.Lattice WilliamsSSE.Order Module
variable {E F : Type} [Ring E] [Algebra ℚ E] [Ring F] [Algebra ℚ F]
  {Λ : Subring E} {Ω : Subring F} {π : E →ₐ[ℚ] F} {I : Ideal E}
  {s m r b n h u H v B i j ℓ : ℕ} {o : Basis (Fin s) ℚ E} {o' : Basis (Fin n) ℚ F}
  {a : Gauge E} {g : Gauge F} {D : Fin s → Dual ℚ F} {x y : E}

variable [FiniteDimensional ℚ E]

abbrev discard (E : Type) [Ring E] [Algebra ℚ E] [FiniteDimensional ℚ E] :=
  cut (isTrace (D:=E)) (fun _ => Commute.one_left _)

abbrev reduced (E : Type) [Ring E] [Algebra ℚ E] [FiniteDimensional ℚ E] :=
  Ideal.Quotient.mkₐ ℚ (discard E)

theorem vanish [I.IsTwoSided] (w : Reduction π 1 (regular E)) (e : ∀ x, x ∈ I ↔ π x=0)
    (v : finrank ℚ E=s) : I^(s+1)=⊥ := by
  apply bot_unique
  intro x l
  have k := w.killed (i:=RingHom.id E) (s:=1) (I:=I) (fun _ _ h => h)
    (fun u hu => (e u).mp hu) (n:=s+1) (by omega) x l
  rw [one_pow,one_mul] at k
  exact k

theorem shrink (w : Reduction π 1 (regular E)) :
    finrank ℚ F ≤ finrank ℚ E :=
  LinearMap.finrank_le_finrank_of_surjective (show Function.Surjective π.toLinearMap from w.onto)

omit [FiniteDimensional ℚ E] in
theorem equal_parts {e f : E} (p : Corner.Fraction e f) :
    finrank ℚ (part e)=finrank ℚ (part f) := by
  let u : part e ≃ₗ[ℚ] part f :=
    { act p.src with
      invFun := act p.dst
      left_inv := fun v => Subtype.ext (show v.val*p.forward*p.back=v.val by
        rw [mul_assoc,p.left,v.property])
      right_inv := fun v => Subtype.ext (show v.val*p.back*p.forward=v.val by
        rw [mul_assoc,p.right,v.property]) }
  exact u.finrank_eq

end WilliamsSSE.Paper.StableOrder
end
