import Paper.OrderCorrespondence

/-! # The isomorphism test including its rank precondition -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.OrderLocalization
open WilliamsSSE.Order Corner Module
variable {E : Type} [Ring E] [Algebra ℚ E] {Λ : Subring E} {z e f : E}
  {s d r n : ℕ} {o : Basis (Fin s) ℚ E}
  {b : Basis (Fin n) ℚ (part e)} {c : Basis (Fin n) ℚ (part f)}

def rational (t : Pair Λ z e f) : part e ≃ₗ[ℚ] part f where
  toLinearMap := act t.src
  invFun := act t.dst
  left_inv v := by
    apply Subtype.ext
    change v.val*t.forward*t.back=v.val
    rw [mul_assoc,t.left]
    exact v.property
  right_inv v := by
    apply Subtype.ext
    change v.val*t.back*t.forward=v.val
    rw [mul_assoc,t.right]
    exact v.property

theorem mismatch (a : Central Λ z)
    (he : e ∈ Λ) (hf : f ∈ Λ) (p : e*e=e) (q : f*f=f)
    (h : finrank ℚ (part e) ≠ finrank ℚ (part f)) :
    ¬ Nonempty (summand (ringAt a) e ≃ₗ[ringAt a] summand (ringAt a) f) := by
  rintro ⟨F⟩
  exact h (rational (toPair he hf p q F)).finrank_eq

theorem decision (a : Central Λ z)
    (p : Input Λ z o d r) (u : Data Λ o e b) (v : Data Λ o f c) :
    Address.choose (Address.reduce d (Local.coeff o z)) d r (model o c) (model o b) = true ↔
    Nonempty (summand (ringAt a) e ≃ₗ[ringAt a] summand (ringAt a) f) :=
  (Corner.decide p u v).trans (corresponds a u.mem v.mem u.fixed v.fixed)

end WilliamsSSE.Paper.OrderLocalization
end
