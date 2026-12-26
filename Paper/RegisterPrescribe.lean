import Paper.RegisterClockValue

/-! # Lifts with a prescribed forward numerator -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Corner
open WilliamsSSE.Order
variable {E F : Type} [Ring E] [Ring F] {Λ : Subring E} {Ω : Subring F}
  {e f g x y z t : E} {n m k j h : ℕ} {π : E →+* F}

theorem Reduction.prescribe (r : Reduction Λ Ω π z h) (u : Object Λ z e) (v : Object Λ z f)
    {y : F} (a : Arrow (π e) (π f) y) {b : E} (m : b ∈ Λ) (p : π b=(π z)^k*y) :
    ∃ x, Arrow e f x ∧ π x=y ∧ At Λ z k x ∧ z^k*x=e*b*f := by
  obtain ⟨x,w⟩ := r.undo k (e*b*f)
  have left : e*(e*b*f)=e*b*f := by rw [← mul_assoc,← mul_assoc,u.idemp]
  have right : e*b*f*f=e*b*f := by rw [mul_assoc,v.idemp]
  refine ⟨x,⟨r.cancel k ?_,r.cancel k ?_⟩,?_,?_,w⟩
  · rw [← mul_assoc,((r.central e).pow_left _).eq,mul_assoc,w,left]
  · rw [← mul_assoc,w,right]
  swap
  · rw [At,w];exact Λ.mul_mem (Λ.mul_mem u.mem m) v.mem
  obtain ⟨t,s,_⟩ := r.inverse k
  have q : π (z^k) * π x = π (z^k) * y := by
    rw [← map_mul,w,map_mul,map_mul,p,map_pow,← mul_assoc,
      ← map_pow,← map_mul,← ((r.central e).pow_left k).eq,map_mul,mul_assoc,mul_assoc,a.dst,a.src]
  have g := congrArg (π t * ·) q
  have i : π t * π (z^k)=1 := by rw [← map_mul,s,map_one]
  simpa only [← mul_assoc,i,one_mul] using g

theorem Reduction.fixed_lift (r : Reduction Λ Ω π z h)
    (u : Object Λ z e) (v : Object Λ z f)
    (p : Pair Ω (π z) (π e) (π f)) (q : Cleared Ω (π z) k p.forward p.back)
    {U : E} (m : U ∈ Λ) (r₀ : π U=(π z)^k*p.forward) :
    ∃ w : Pair Λ z e f, π w.forward = p.forward ∧ π w.back = p.back ∧
      Cleared Λ z (2*h*k) w.forward w.back ∧ z^k*w.forward=e*U*f := by
  obtain ⟨x,b,l,i,w₀⟩ := r.prescribe u v p.src m r₀
  obtain ⟨y,c,t,j⟩ := r.lift_one v u p.dst q.2
  obtain ⟨α,β⟩ := r.back u v b c (by rw [map_mul,l,t,p.left]) (by rw [map_mul,t,l,p.right])
  let w := correction x y (h-1)
  have d : Arrow f e w := in_corner b c _
  have wt : At Λ z (2*h*k) w := (correction_time r.mem r.central i j _).mono r.mem
    (Nat.mul_le_mul_right _ (by have := r.pos;omega))
  have xt : At Λ z (2*h*k) x := i.mono r.mem (by
    simpa using Nat.mul_le_mul_right k (show 1 ≤ 2*h by have := r.pos;omega))
  refine ⟨⟨x,w,b,d,α,β,⟨_,xt⟩,⟨_,wt⟩⟩,l,?_,⟨xt,wt⟩,w₀⟩
  change π w = p.back
  calc
    _ = π w * (p.forward * p.back) := by rw [p.left,← map_mul,d.dst]
    _ = _ := by rw [← mul_assoc,← l,← map_mul,show w*x=f from β,p.dst.src]

end WilliamsSSE.Paper.Corner
end
