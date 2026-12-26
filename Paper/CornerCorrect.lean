import Paper.CornerClock

/-! # A finite geometric correction with at most two extra factors per iteration -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Corner
open WilliamsSSE.Order
variable {E F : Type} [Ring E] [Ring F] {Λ : Subring E} {Ω : Subring F}
  {e f g x y z t : E} {n m k j h : ℕ} {π : E →+* F}

def correction (x y : E) : ℕ → E
  | 0 => y
  | j+1 => y + correction x y j - y*x*correction x y j

theorem in_corner (a : Arrow e f x) (b : Arrow f e y) (j : ℕ) :
    Arrow f e (correction x y j) := by
  induction j with
  | zero => exact b
  | succ j ih => exact (b.add ih).sub ((b.mul a).mul ih)

theorem error_left (p : e*e=e) (a : Arrow e f x) (b : Arrow f e y) (j : ℕ) :
    e - x * correction x y j = (e-x*y)^(j+1) := by
  induction j with
  | zero => simp [correction]
  | succ j ih =>
    have s : e*(x*correction x y j)=x*correction x y j := by rw [← mul_assoc,a.src]
    have q : x*y*e=x*y := (a.mul b).dst
    rw [pow_succ',← ih,correction,sub_mul e (x*y),mul_sub e,mul_sub (x*y),p,s,q]
    noncomm_ring

theorem error_right (p : f*f=f) (a : Arrow e f x) (b : Arrow f e y) (j : ℕ) :
    f - correction x y j * x = (f-y*x)^(j+1) := by
  induction j with
  | zero => simp [correction]
  | succ j ih =>
    have l := (in_corner a b j).src
    rw [pow_succ',← ih,correction]
    have s : f*(correction x y j * x)=correction x y j * x := by rw [← mul_assoc,l]
    have q : y*x*f=y*x := (b.mul a).dst
    rw [sub_mul f (y*x),mul_sub f,mul_sub (y*x),p,s,q]
    noncomm_ring

theorem correction_time (u : z ∈ Λ) (a : ∀ v, Commute z v)
    (p : At Λ z k x) (q : At Λ z k y) (j : ℕ) :
    At Λ z ((2*j+1)*k) (correction x y j) := by
  induction j with
  | zero => simpa [correction] using q
  | succ j ih =>
    have eq : (2*(j+1)+1)*k = k+k+(2*j+1)*k := by ring
    rw [correction,eq]
    exact ((q.mono u (by omega)).add (ih.mono u (by omega))).sub ((q.mul p a).mul ih a)

end WilliamsSSE.Paper.Corner
end
