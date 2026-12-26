import Paper.CornerPairs

/-! # Composition in the localized corner groupoid -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Corner
open WilliamsSSE.Order
variable {E : Type} [Ring E] {Λ : Subring E} {e f g x y z : E}

theorem Inside.mul (a : ∀ y, Commute z y) (p : Inside Λ z x) (q : Inside Λ z y) :
    Inside Λ z (x*y) := by
  obtain ⟨m,p⟩ := p
  obtain ⟨l,q⟩ := q
  refine ⟨m+l,?_⟩
  have h : z^(m+l)*(x*y) = z^m*x*(z^l*y) := by
    rw [pow_add,mul_assoc,mul_assoc,← mul_assoc (z^l),((a x).pow_left l).eq,mul_assoc]
  rw [h]
  exact Λ.mul_mem p q

def Pair.self (z : E) (p : e*e=e) (l : e ∈ Λ) : Pair Λ z e e :=
  ⟨e,e,⟨p,p⟩,⟨p,p⟩,p,p,⟨0,by simpa using l⟩,⟨0,by simpa using l⟩⟩

def Pair.join (a : ∀ y, Commute z y) (p : Pair Λ z e f) (q : Pair Λ z f g) :
    Pair Λ z e g where
  forward := p.forward*q.forward
  back := q.back*p.back
  src := p.src.mul q.src
  dst := q.dst.mul p.dst
  left := by rw [mul_assoc,← mul_assoc q.forward,q.left,p.dst.src,p.left]
  right := by rw [mul_assoc,← mul_assoc p.back,p.right,q.src.src,q.right]
  start := Inside.mul a p.start q.start
  finish := Inside.mul a q.finish p.finish

@[ext] theorem Pair.ext {p q : Pair Λ z e f} (h : p.forward=q.forward) : p=q := by
  have l : p.back=q.back := by
    calc
      _ = p.back*(q.forward*q.back) := by rw [q.left,p.dst.dst]
      _ = _ := by rw [← h,← mul_assoc,p.right,q.dst.src]
  cases p
  cases q
  congr

structure Object (Λ : Subring E) (z e : E) : Prop where
  central : ∀ x, Commute z x
  mem : e ∈ Λ
  idemp : e*e=e

structure Loop (o : Object Λ z e) where
  val : Pair Λ z e e

end WilliamsSSE.Paper.Corner
end
