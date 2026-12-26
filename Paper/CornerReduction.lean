import Paper.CornerLift

/-! # Reduction on the corner group, including its kernel -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Corner
open WilliamsSSE.Order
variable {E F : Type} [Ring E] [Ring F] {Λ : Subring E} {Ω : Subring F}
  {e f g x y z t : E} {n m k j h : ℕ} {π : E →+* F}

variable {O : Object Λ z e} {O' : Object Ω (π z) (π e)}

theorem arrow (π : E →+* F) (p : Arrow e f x) : Arrow (π e) (π f) (π x) :=
  ⟨by rw [← map_mul,p.src],by rw [← map_mul,p.dst]⟩

theorem Reduction.inside (r : Reduction Λ Ω π z h) (p : Inside Λ z x) :
    Inside Ω (π z) (π x) := by
  obtain ⟨i,a⟩ := p
  exact ⟨i,by rw [← map_pow,← map_mul];exact r.maps _ a⟩

def Reduction.down (r : Reduction Λ Ω π z h) (p : Pair Λ z e f) : Pair Ω (π z) (π e) (π f) :=
  ⟨π p.forward,π p.back,arrow _ p.src,arrow _ p.dst,by rw [← map_mul,p.left],
    by rw [← map_mul,p.right],r.inside p.start,r.inside p.finish⟩

def Reduction.drop (r : Reduction Λ Ω π z h) (O : Object Λ z e)
    (O' : Object Ω (π z) (π e)) : Loop O →* Loop O' where
  toFun u := ⟨r.down u.val⟩
  map_one' := Loop.ext rfl
  map_mul' u v := Loop.ext (map_mul _ v.val.forward u.val.forward)

theorem Reduction.kernel (r : Reduction Λ Ω π z h) (O' : Object Ω (π z) (π e)) (u : Loop O) :
    r.drop O O' u = 1 ↔ ∃ v, π v=0 ∧ Arrow e e v ∧ u.val.forward=e+v := by
  constructor
  · intro p
    have t : π u.val.forward = π e := congrArg (fun q : Loop O' => q.val.forward) p
    exact ⟨u.val.forward-e,by rw [map_sub,t,sub_self],
      u.val.src.sub (show Arrow e e e from ⟨O.idemp,O.idemp⟩),by abel⟩
  rintro ⟨v,t,_,p⟩
  apply Loop.ext
  change π u.val.forward = π e
  rw [p,map_add,t,add_zero]

theorem Pair.exponent (p : Pair Λ z e f) (t : z ∈ Λ) :
    ∃ k, Cleared Λ z k p.forward p.back := by
  obtain ⟨i,x⟩ := p.start
  obtain ⟨j,y⟩ := p.finish
  exact ⟨max i j,At.mono t (show At Λ z i p.forward from x) (le_max_left ..),
    At.mono t (show At Λ z j p.back from y) (le_max_right ..)⟩

theorem Reduction.surj (r : Reduction Λ Ω π z h) (O : Object Λ z e)
    (O' : Object Ω (π z) (π e)) : Function.Surjective (r.drop O O') := by
  intro u
  obtain ⟨k,p⟩ := u.val.exponent (r.maps _ r.mem)
  obtain ⟨w,l,_⟩ := r.lift O O u.val p
  exact ⟨⟨w⟩,Loop.ext l⟩

end WilliamsSSE.Paper.Corner
end
