import Paper.OrderFractions

/-! # Every left linear map of summands is right multiplication -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.OrderLocalization
open WilliamsSSE.Order Corner
variable {E : Type} [Ring E] {Λ : Subring E} {e f x y z : E}

variable {O : Subring E}

def mult (hx : x ∈ O) (h : Arrow e f x) :
    summand O e →ₗ[O] summand O f where
  toFun v := ⟨v.val * ⟨x,hx⟩,show v.val.val*x*f=v.val.val*x by rw [mul_assoc,h.dst]⟩
  map_add' := fun v w => Subtype.ext (add_mul v.val w.val ⟨x,hx⟩)
  map_smul' := fun c v => Subtype.ext (mul_assoc c v.val ⟨x,hx⟩)

theorem mult_val (hx : x ∈ O) (h : Arrow e f x) (w : summand O e) :
    (mult hx h w).val.val = w.val.val*x := rfl

theorem at_idem (he : e ∈ O) (p : e*e=e) (w : summand O e) :
    w.val • idem he p = w := Subtype.ext (Subtype.ext (fixed w))

theorem evaluation (he : e ∈ O) (p : e*e=e)
    (F : summand O e →ₗ[O] summand O f) (w : summand O e) :
    (F w).val.val = w.val.val * (F (idem he p)).val.val := by
  have h := F.map_smul w.val (idem he p)
  rw [at_idem] at h
  exact congrArg (fun t : summand O f => t.val.val) h

theorem arrow (he : e ∈ O) (p : e*e=e)
    (F : summand O e →ₗ[O] summand O f) :
    Arrow e f (F (idem he p)).val.val :=
  ⟨(evaluation he p F (idem he p)).symm,fixed _⟩

theorem evaluation_inverse (he : e ∈ O) (hf : f ∈ O) (p : e*e=e) (q : f*f=f)
    (F : summand O e ≃ₗ[O] summand O f) :
    (F (idem he p)).val.val * (F.symm (idem hf q)).val.val = e := by
  have m := evaluation hf q F.symm.toLinearMap (F (idem he p))
  change (F.symm (F _)).val.val = _ at m
  rw [F.symm_apply_apply] at m
  exact m.symm

end WilliamsSSE.Paper.OrderLocalization
end
