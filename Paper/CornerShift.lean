import Paper.CornerLayer
import Paper.CornerPeriod

/-! # Passing from a localized point to an integral point on one radical layer -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Corner
open WilliamsSSE.Order
variable {E F : Type} [Ring E] [Ring F] {Λ : Subring E} {Ω : Subring F}
  {e f g x y z t : E} {n m k j h : ℕ} {π : E →+* F}
variable {O : Object Λ z e} {u v : Loop O} {I : Ideal E}
  {P : Subgroup (Loop O)}

theorem step_down (r : Reduction Λ Ω π z h) (p : Periodic Λ z m)
    (q : Inside Λ z x) (a : Arrow e e x) (b : x ∈ I^n) (u : Object Λ z e) :
    ∃ w y, w ∈ Λ ∧ Arrow e e w ∧ w ∈ I^n ∧ Inside Λ z y ∧ Arrow e e y ∧ y ∈ I^n ∧
      x = w + m • y := by
  obtain ⟨k,l⟩ := q
  obtain ⟨i,j,t,v,s,f⟩ := p k
  obtain ⟨c,d,g⟩ := r.inverse i
  let y := e * (c * (v*x))
  have d' : At Λ z i c := by rw [At,g];exact Λ.one_mem
  have v' : At Λ z 0 v := At.integral s
  have ly : At Λ z (0+(i+(0+k))) y :=
    (At.integral u.mem).mul (d'.mul (v'.mul l r.central) r.central) r.central
  refine ⟨z^j*x,y,At.mono r.mem l t,a.delay r.central j,Ideal.mul_mem_left _ _ b,
    ⟨_,ly⟩,⟨?_,?_⟩,Ideal.mul_mem_left _ _ (Ideal.mul_mem_left _ _ (Ideal.mul_mem_left _ _ b)),?_⟩
  · unfold y
    rw [← mul_assoc,u.idemp]
  · unfold y
    rw [mul_assoc,mul_assoc,mul_assoc,a.dst]
  have w : x = z^j*x + m • (c*(v*x)) := by
    calc
      _ = c*(z^i*x) := by rw [← mul_assoc,d,one_mul]
      _ = _ := by
        rw [f,add_mul,mul_add,pow_add,mul_assoc (z^i),
          ← mul_assoc c (z^i),d,one_mul,smul_mul_assoc,mul_smul_comm]
  have e₀ := congrArg (e * ·) w
  rw [a.src,mul_add,(a.delay r.central j).src,mul_smul_comm] at e₀
  exact e₀

theorem Reduction.principal (r : Reduction Λ Ω π z h) (O : Object Λ z e)
    (a : Arrow e e x) (w : π x=0) (p : At Λ z k x) :
    ∃ u : Loop O, dev u=x ∧ Cleared Λ z (2*h*k) u.val.forward u.val.back := by
  have i : Arrow e e e := ⟨O.idemp,O.idemp⟩
  have v := i.add a
  have t : π (e+x)=π e := by rw [map_add,w,add_zero]
  obtain ⟨α,β⟩ := r.back O O v i (by rw [v.dst,t]) (by rw [v.src,t])
  have j : At Λ z k e := (At.integral O.mem).mono r.mem (Nat.zero_le k)
  have f := (j.add p).mono r.mem (show k ≤ 2*h*k by
    simpa using Nat.mul_le_mul_right k (show 1 ≤ 2*h by have := r.pos;omega))
  have g := (correction_time r.mem r.central (j.add p) j (h-1)).mono r.mem
    (Nat.mul_le_mul_right k (show 2*(h-1)+1 ≤ 2*h by have := r.pos;omega))
  exact ⟨⟨⟨e+x,_,v,in_corner v i _,α,β,⟨_,f⟩,⟨_,g⟩⟩⟩,add_sub_cancel_left _ _,f,g⟩

end WilliamsSSE.Paper.Corner
end
