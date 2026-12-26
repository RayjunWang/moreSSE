import Paper.OrderEvaluations

/-! # Isomorphism of the actual localized left modules -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.OrderLocalization
open WilliamsSSE.Order Corner
variable {E : Type} [Ring E] {Λ : Subring E} {e f x y z : E}

variable (a : Central Λ z)

def ofPair (t : Pair Λ z e f) :
    summand (ringAt a) e ≃ₗ[ringAt a] summand (ringAt a) f where
  toLinearMap := mult t.start t.src
  invFun := mult t.finish t.dst
  left_inv v := by
    apply Subtype.ext
    apply Subtype.ext
    change v.val.val*t.forward*t.back=v.val.val
    rw [mul_assoc,t.left,fixed]
  right_inv v := by
    apply Subtype.ext
    apply Subtype.ext
    change v.val.val*t.back*t.forward=v.val.val
    rw [mul_assoc,t.right,fixed]

variable {a}

def toPair (he : e ∈ Λ) (hf : f ∈ Λ) (p : e*e=e) (q : f*f=f)
    (F : summand (ringAt a) e ≃ₗ[ringAt a] summand (ringAt a) f) :
    Pair Λ z e f where
  forward := (F (idem (embed a he) p)).val.val
  back := (F.symm (idem (embed a hf) q)).val.val
  src := arrow (embed a he) p F.toLinearMap
  dst := arrow (embed a hf) q F.symm.toLinearMap
  left := evaluation_inverse _ _ p q F
  right := evaluation_inverse _ _ q p F.symm
  start := (F _).val.property
  finish := (F.symm _).val.property

theorem corresponds (a : Central Λ z) (he : e ∈ Λ) (hf : f ∈ Λ) (p : e*e=e) (q : f*f=f) :
    Nonempty (Pair Λ z e f) ↔
    Nonempty (summand (ringAt a) e ≃ₗ[ringAt a] summand (ringAt a) f) :=
  ⟨fun ⟨t⟩ => ⟨ofPair a t⟩,fun ⟨F⟩ => ⟨toPair he hf p q F⟩⟩

end WilliamsSSE.Paper.OrderLocalization
end
