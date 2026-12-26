import Paper.CornerClock

/-! # Lifting an individual element from a quotient corner without losing its exponent -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Corner
open WilliamsSSE.Order
variable {E F : Type} [Ring E] [Ring F] {Λ : Subring E} {Ω : Subring F}
  {e f g x y z t : E} {n m k j h : ℕ} {π : E →+* F}

theorem Reduction.inverse (r : Reduction Λ Ω π z h) (k : ℕ) :
    ∃ w : E, w*z^k=1 ∧ z^k*w=1 := by
  obtain ⟨v,p⟩ := r.unit
  have s := r.central v
  exact ⟨v^k,by rw [← s.symm.mul_pow,p,one_pow],by rw [← s.mul_pow,s.eq,p,one_pow]⟩

theorem Reduction.undo (r : Reduction Λ Ω π z h) (k : ℕ) (x : E) :
    ∃ u, z^k*u=x := by
  obtain ⟨w,_,s⟩ := r.inverse k
  exact ⟨w*x,by rw [← mul_assoc,s,one_mul]⟩

theorem Reduction.cancel (r : Reduction Λ Ω π z h) (k : ℕ) {x y : E}
    (p : z^k*x=z^k*y) : x=y := by
  obtain ⟨w,q,_⟩ := r.inverse k
  have v := congrArg (w * ·) p
  simpa only [← mul_assoc,q,one_mul] using v

theorem Reduction.lift_one (r : Reduction Λ Ω π z h) (u : Object Λ z e) (v : Object Λ z f)
    {y : F} (a : Arrow (π e) (π f) y) (l : (π z)^k*y ∈ Ω) :
    ∃ x, Arrow e f x ∧ π x=y ∧ At Λ z k x := by
  obtain ⟨b,m,p⟩ := r.onto _ l
  obtain ⟨x,w⟩ := r.undo k (e*b*f)
  have left : e*(e*b*f)=e*b*f := by rw [← mul_assoc,← mul_assoc,u.idemp]
  have right : e*b*f*f=e*b*f := by rw [mul_assoc,v.idemp]
  refine ⟨x,⟨r.cancel k ?_,r.cancel k ?_⟩,?_,by rw [At,w];exact Λ.mul_mem (Λ.mul_mem u.mem m) v.mem⟩
  · rw [← mul_assoc,((r.central e).pow_left _).eq,mul_assoc,w,left]
  · rw [← mul_assoc,w,right]
  obtain ⟨t,s,_⟩ := r.inverse k
  have q : π (z^k) * π x = π (z^k) * y := by
    rw [← map_mul,w,map_mul,map_mul,p,map_pow,← mul_assoc,
      ← map_pow,← map_mul,← ((r.central e).pow_left k).eq,map_mul,mul_assoc,mul_assoc,a.dst,a.src]
  have g := congrArg (π t * ·) q
  have i : π t * π (z^k)=1 := by rw [← map_mul,s,map_one]
  simpa only [← mul_assoc,i,one_mul] using g

end WilliamsSSE.Paper.Corner
end
