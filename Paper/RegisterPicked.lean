import Paper.RegisterDelivered

/-! # Choosing lifts with fixed coordinates -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Machine
open Polynomial
variable {X Y Z : Type} {n f g a b : X → ℕ}
open Module Corner
open WilliamsSSE.Order (part)
variable {E F : Type} [Ring E] [Ring F] [Algebra ℚ E] [Algebra ℚ F]
  {Λ : Subring E} {Ω : Subring F} {π : E →+* F} {z e f : E}
  {s t n d h k m r r' a N M H B : ℕ}
  {o : Basis (Fin s) ℚ E} {b : Basis (Fin t) ℚ F}
  {L : Fin t → E}
  {c : Basis (Fin n) ℚ (part (π e))} {l : Basis (Fin n) ℚ (part (π f))}

theorem sizeTime_le (p : 0<h) (k : ℕ) : k≤2*h*k := by
  simpa using Nat.mul_le_mul_right k (show 1≤2*h by omega)

theorem pick_lift (u : Reduction Λ Ω π z h)
    (O : Object Λ z e) (W : Object Λ z f) (i : Forms.Integral Ω.toAddSubgroup b)
    (j : ∀ l, L l ∈ Λ) (t : ∀ l, π (L l)=b l)
    (p : Pair Ω (π z) (π e) (π f)) (q : Cleared Ω (π z) k p.forward p.back) :
    ∃ y : Pair Λ z e f, u.down y=p ∧ Cleared Λ z (2*h*k) y.forward y.back ∧ Built π b L k y := by
  obtain ⟨m,w⟩ := sectionAt_spec i q.1 j t
  obtain ⟨y,c,_,s,a⟩ := u.fixed_lift O W p q m w
  refine ⟨y,Pair.ext c,s,?_⟩
  rw [Built,c,a]

end WilliamsSSE.Paper.Machine
end
