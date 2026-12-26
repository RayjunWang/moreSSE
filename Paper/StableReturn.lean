import Paper.StableSized
import Paper.PhaseFromBlocks

/-! # The localized inverse of a supplied lag pair -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.StableOrder
open Module WilliamsSSE.Order
variable {E F : Type} [Ring E] [Ring F] {Λ : Subring E}
  {P Q t u x y : E} {m n k j q : ℕ}

theorem send_cross {e f : E} (a : Cross t e f x y k) (i : E →+* F) :
    Cross (i t) (i e) (i f) (i x) (i y) k :=
  ⟨Corner.arrow _ a.a,Corner.arrow _ a.b,by rw [← map_mul,a.first,map_mul,map_pow],
    by rw [← map_mul,a.last,map_mul,map_pow]⟩

theorem time_reverse {e f : E} (a : Cross t e f x y k)
    (g : ∀ x, Commute t x) (p : Corner.Pair Λ t e f) (v : p.forward=x) :
    t^k*p.back=y := by
  calc
    _ = t^k*(p.back*e) := by rw [p.dst.dst]
    _ = p.back*(t^k*e) := by rw [← mul_assoc,((g p.back).pow_left _).eq,mul_assoc]
    _ = y := by rw [← a.first,← v,← mul_assoc,p.right,a.b.src]

end WilliamsSSE.Paper.StableOrder
end
