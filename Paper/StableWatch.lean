import Paper.StableAdjoin
import Paper.CornerClockRead

/-! # Time and multiplication on the stable summand -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.StableOrder
open Module WilliamsSSE.Order
variable {E F : Type} [Ring E] [Ring F] {Λ : Subring E}
  {P Q t u x y : E} {m n k j q : ℕ}

theorem Projection.collapse (p : Projection t P n) (x y : E) : P*x*(P*y)=P*(x*y) := by
  rw [← mul_assoc,mul_assoc P x,← (p.central x).eq,← mul_assoc,p.fixed,mul_assoc]

theorem Projection.clock_mul (p : Projection t P n) (x : E) : P*(clock t P*x)=t*(P*x) := by
  rw [← mul_assoc,clock,mul_add,← mul_assoc,(p.time P).symm.eq,mul_assoc,p.fixed,
    mul_sub,mul_one,p.fixed,sub_self,add_zero,mul_assoc]

theorem Projection.cleared (p : Projection t P n) (v : t ∈ Λ) (h : x ∈ adjoin Λ p) :
    t^n*(P*x) ∈ Λ := by
  obtain ⟨u,a,y,b,rfl⟩ := h
  rw [← mul_assoc,p.right,mul_add,← mul_assoc,p.right]
  exact Λ.add_mem (Λ.mul_mem (Λ.pow_mem v n) a) (Λ.mul_mem (Λ.pow_mem v n) b)

theorem Projection.object (p : Projection t P n) (a : x ∈ Λ) (b : x*x=x) :
    Corner.Object (adjoin Λ p) (clock t P) (P*x) :=
  ⟨p.clock_comm,(adjoin Λ p).mul_mem (projection_mem p _) (includes p _ a),
    by rw [p.collapse,b]⟩

variable [Algebra ℚ E] [Algebra ℚ F] {ι : E →ₐ[ℚ] F}

def watch (ι : E →ₐ[ℚ] F) (P : E) : E →ₗ[ℚ] F :=
  ι.toLinearMap.comp (LinearMap.mulLeft ℚ P)

theorem observe (ι : E →ₐ[ℚ] F) (P x : E) : watch ι P x=ι (P*x) := rfl

theorem Projection.product (p : Projection t P n) (ι : E →ₐ[ℚ] F) (x y : E) :
    watch ι P (x*y)=watch ι P x*watch ι P y := by
  rw [observe,observe,observe,← map_mul,p.collapse]

end WilliamsSSE.Paper.StableOrder
end
