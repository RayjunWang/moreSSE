import Paper.StableProjection

/-! # The projection belongs to every rational subalgebra containing the time element -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.StableOrder
open Module WilliamsSSE.Order
variable {E F : Type} [Ring E] [Ring F] {P Q t u x y : E} {m n k j q d : ℕ}

theorem Projection.unique (p : Projection t P n) (q : Projection t Q n) : P=Q := by
  have r : P*Q=P := by
    rw [(p.central Q).eq]
    obtain ⟨c,b⟩ := p.range
    rw [b,← mul_assoc,q.left]
  obtain ⟨c,b⟩ := q.range
  rw [← r,b,← mul_assoc,p.left]

variable [Algebra ℚ E] [FiniteDimensional ℚ E]

theorem Projection.restrict (p : Projection t P n) (a : finrank ℚ E ≤ n)
    (S : Subalgebra ℚ E) (u : t ∈ S) :
    ∃ Q : S, Projection (⟨t,u⟩ : S) Q n ∧ Q.val=P := by
  have h : ∀ x : S, Commute (⟨t,u⟩ : S) x := fun x => Subtype.ext (p.time x.val).eq
  have b : finrank ℚ S ≤ n := (Submodule.finrank_le S.toSubmodule).trans a
  obtain ⟨Q,v⟩ := projection h b
  refine ⟨Q,v,Projection.unique (t:=t) ?_ p⟩
  constructor
  · exact p.time
  · have e := congrArg S.val v.left
    simpa only [map_mul,map_pow,Subalgebra.val_apply] using e
  obtain ⟨r,w⟩ := v.range
  refine ⟨r.val,?_⟩
  simpa only [map_mul,map_pow,Subalgebra.val_apply] using congrArg S.val w

theorem Projection.polynomial (p : Projection t P n) (a : finrank ℚ E ≤ n) :
    ∃ f : Polynomial ℚ, Polynomial.aeval t f=P := by
  let S := (Polynomial.aeval (R:=ℚ) t).range
  have u : t ∈ S := ⟨Polynomial.X,Polynomial.aeval_X _⟩
  obtain ⟨Q,_,b⟩ := p.restrict a S u
  rw [← b]
  exact Q.property

end WilliamsSSE.Paper.StableOrder
end
