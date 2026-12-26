import Paper.StableMap

/-! # Passing from an integer lag pair to the two localized corners -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.StableOrder
open Module WilliamsSSE.Order
variable {E F : Type} [Ring E] [Ring F] {Λ : Subring E}
  {P Q t u x y : E} {m n k j q : ℕ}

theorem Projection.clock_power (p : Projection t P n) (x : E) (j : ℕ) :
    clock t P^j*(P*x)=P*(t^j*x) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ',mul_assoc,ih,← mul_assoc,← (p.central _).eq,mul_assoc,p.clock_mul,
      pow_succ',mul_assoc,← mul_assoc t P,(p.time P).eq,mul_assoc]

theorem Projection.arrow {e f : E} (p : Projection t P n) (a : Arrow e f x) :
    Arrow (P*e) (P*f) (P*x) :=
  ⟨by rw [p.collapse,a.src],by rw [p.collapse,a.dst]⟩

theorem Projection.pass {e f : E} (p : Projection t P n) (a : Cross t e f x y k) :
    Cross (clock t P) (P*e) (P*f) (P*x) (P*y) k :=
  ⟨p.arrow a.a,p.arrow a.b,by rw [p.collapse,a.first,p.clock_power],
    by rw [p.collapse,a.last,p.clock_power]⟩

theorem divide_pair {e f : E} (a : Cross t e f x y k) (g : ∀ w, Commute t w)
    (t₀ : ∃ z, z*t=1) (l : x ∈ Λ) (r : y ∈ Λ) :
    ∃ p : Corner.Pair Λ t e f, p.forward=x := by
  obtain ⟨s,h⟩ := t₀
  have w : s^k*t^k=1 := by rw [← (g s).symm.mul_pow,h,one_pow]
  have v : t^k*s^k=1 := ((g s).pow_left k |>.pow_right k).eq.trans w
  have c (x : E) : Commute s x := by
    show s*x=x*s
    calc
      _ = s*(x*(t*s)) := by rw [(g s).eq,h,mul_one]
      _ = _ := by rw [← mul_assoc x,← (g x).eq,← mul_assoc,← mul_assoc,h,one_mul]
  refine ⟨⟨x,_,a.a,a.b.delay c k,?_,?_,⟨0,by simpa using l⟩,⟨k,?_⟩⟩,rfl⟩
  · rw [← mul_assoc,← ((c x).pow_left k).eq,mul_assoc,a.first,← mul_assoc,w,one_mul]
  · rw [mul_assoc,a.last,← mul_assoc,w,one_mul]
  rw [← mul_assoc,v,one_mul]
  exact r

theorem Projection.initial {e f : E} (p : Projection t P (n+1))
    (a : Cross t e f x y k) (l : x ∈ Λ) (r : y ∈ Λ) :
    ∃ q : Corner.Pair (adjoin Λ p) (clock t P) (P*e) (P*f), q.forward=P*x :=
  divide_pair (p.pass a) p.clock_comm p.unit
    ((adjoin Λ p).mul_mem (projection_mem p _) (includes p _ l))
    ((adjoin Λ p).mul_mem (projection_mem p _) (includes p _ r))

end WilliamsSSE.Paper.StableOrder
end
