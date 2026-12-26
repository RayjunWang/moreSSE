import Paper.CornerSection
import Paper.CornerCorrect

/-! # Both directions lift with common clearing exponent at most twice the nilpotence bound -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Corner
open WilliamsSSE.Order
variable {E F : Type} [Ring E] [Ring F] {Λ : Subring E} {Ω : Subring F}
  {e f g x y z t : E} {n m k j h : ℕ} {π : E →+* F}

theorem Reduction.back (r : Reduction Λ Ω π z h)
    (u : Object Λ z e) (v : Object Λ z f)
    (a : Arrow e f x) (b : Arrow f e y) (p : π (x*y)=π e) (q : π (y*x)=π f) :
    x*correction x y (h-1)=e ∧ correction x y (h-1)*x=f := by
  have t : h-1+1=h := Nat.sub_add_cancel r.pos
  have j := error_left u.idemp a b (h-1)
  have l := error_right v.idemp a b (h-1)
  rw [t,r.nil _ (by rw [map_sub,p,sub_self])] at j
  rw [t,r.nil _ (by rw [map_sub,q,sub_self])] at l
  exact ⟨(sub_eq_zero.mp j).symm,(sub_eq_zero.mp l).symm⟩

theorem Reduction.lift (r : Reduction Λ Ω π z h)
    (u : Object Λ z e) (v : Object Λ z f)
    (p : Pair Ω (π z) (π e) (π f)) (q : Cleared Ω (π z) k p.forward p.back) :
    ∃ w : Pair Λ z e f, π w.forward = p.forward ∧ π w.back = p.back ∧
      Cleared Λ z (2*h*k) w.forward w.back := by
  obtain ⟨x,b,l,i⟩ := r.lift_one u v p.src q.1
  obtain ⟨y,c,t,j⟩ := r.lift_one v u p.dst q.2
  obtain ⟨α,β⟩ := r.back u v b c (by rw [map_mul,l,t,p.left]) (by rw [map_mul,t,l,p.right])
  let w := correction x y (h-1)
  have d : Arrow f e w := in_corner b c _
  have wt : At Λ z (2*h*k) w := (correction_time r.mem r.central i j _).mono r.mem
    (Nat.mul_le_mul_right _ (by have := r.pos;omega))
  have xt : At Λ z (2*h*k) x := i.mono r.mem (by
    simpa using Nat.mul_le_mul_right k (show 1 ≤ 2*h by have := r.pos;omega))
  refine ⟨⟨x,w,b,d,α,β,⟨_,xt⟩,⟨_,wt⟩⟩,l,?_,xt,wt⟩
  change π w = p.back
  calc
    _ = π w * (p.forward * p.back) := by rw [p.left,← map_mul,d.dst]
    _ = _ := by rw [← mul_assoc,← l,← map_mul,show w*x=f from β,p.dst.src]

end WilliamsSSE.Paper.Corner
end
