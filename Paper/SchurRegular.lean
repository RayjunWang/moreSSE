import Paper.SchurOrdered

/-! # Scalar pivot identities with acyclic constant support -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.SchurLift
open Williams Williams.Restriction Williams.Restriction.Stable
open Williams.Restriction.Truncation Williams.Layer
open TriangleSymbol
variable {R : Type} [CommRing R] {i j p q k N : ℕ} {l t : List ℕ}
open Scan Layers
variable {M B : Table (RingAt N)} {h : 0 < N}

structure Legal (h : 0 < N) (M : Table (RingAt N)) (p q : ℕ) : Prop where
  first : aug h (M p p)=1
  second : aug h (M q q)=1
  cross : aug h (M p q*M q p)=0

def delta (M : Table (RingAt N)) (p q : ℕ) := M p p*M q q-M p q*M q p

theorem delta_symm (M : Table (RingAt N)) (p q : ℕ) :
    delta M p q=delta M q p := by rw [delta,delta,mul_comm (M p p),mul_comm (M p q)]

theorem Legal.symm (g : Legal h M p q) : Legal h M q p :=
  ⟨g.second,g.first,by rw [mul_comm,g.cross]⟩

theorem Legal.unit (g : Legal h M p q) : aug h (delta M p q)=1 := by
  rw [delta,map_sub,g.cross,map_mul,g.first,g.second,mul_one,sub_zero]

theorem mul_right {a r : R} (e : a*r=1) (x : R) : x*r*a=x := by
  rw [mul_assoc,mul_comm r,e,mul_one]

theorem Legal.next (g : Legal h M p q) : eliminate M p q q=delta M p q*recip (M p p) := by
  rw [eliminate,left,delta,sub_mul,mul_right_comm (M p p),reciprocal g.first,one_mul]
  ring

theorem Legal.remaining (g : Legal h M p q) : aug h (eliminate M p q q)=1 := by
  rw [g.next,map_mul,g.unit,aug_recip g.first,one_mul]

theorem Legal.inverse (g : Legal h M p q) :
    recip (eliminate M p q q)=M p p*recip (delta M p q) := by
  apply reverse_unique (reciprocal g.remaining)
  rw [g.next,← mul_assoc,mul_right (reciprocal g.first),reciprocal g.unit]

theorem second_coefficient {a b c d r s : R} (w : a*r=1) (e : s=a*d-b*c) (x z : R) :
    (z-x*r*b)*a=z*a-x*b ∧
      x*r*s-(z*a-x*b)*(c*r)=x*d-z*c := by
  constructor
  · rw [sub_mul,mul_right_comm (x*r),mul_right w]
  rw [e,mul_sub,← mul_assoc,mul_right w,sub_mul]
  have u : z*a*(c*r)=z*c := by rw [show z*a*(c*r)=z*c*(a*r) by ring,w,mul_one]
  rw [u]
  ring

end WilliamsSSE.Paper.SchurLift
end
