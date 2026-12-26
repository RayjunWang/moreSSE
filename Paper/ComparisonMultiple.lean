import Paper.ComparisonCell

/-! # Reading signed pairs at an arbitrary divisor of the return time -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Comparison
open Matrix Williams Williams.PositiveDelay WilliamsSSE.Linear
open Williams.Components hiding Allowed Recurrent Phases
open WilliamsSSE.Signed (Chain)
open Prescription (Admissible)
variable {I : Type} [Fintype I] [LinearOrder I] {A : Matrix I I ℕ}
  {q k m n p l : ℕ} {g : I → ℕ} {X Y Z U V W : Matrix I I ℤ}
  {B C : Matrix I I ℕ}

theorem Under.raise (a : Under A (p*q) X) : Under (A^p) q X := by
  intro i j t
  rw [← pow_mul]
  exact a i j t

theorem lag_raise (a : PositiveDelay.Signed (ints A) (ints A) X Y (p*q*k)) :
    PositiveDelay.Signed (ints (A^p)) (ints (A^p)) X Y (q*k) := by
  rw [ints_pow]
  refine ⟨intertwine a.forward _,intertwine a.reverse _,?_,?_⟩
  · rw [a.first,← pow_mul,Nat.mul_assoc]
  · rw [a.second,← pow_mul,Nat.mul_assoc]

theorem Move.raise (a : Move A (p*q) X) : Move (A^p) q X := by
  obtain ⟨Y,k,t,h⟩ := a.lag
  exact ⟨a.supp.raise,Y,k,lag_raise t,h.raise⟩

theorem Switch.raise (a : Switch A (p*q) Z) : Switch (A^p) q Z := by
  obtain ⟨W,X,Y,V,l,w,x,y,v,t,rfl⟩ := a
  refine ⟨_,_,_,_,l,w.raise,x.raise,y.raise,v.raise,?_,rfl⟩
  rw [t,ints_pow,← pow_mul,Nat.mul_assoc]

theorem Switch.allowed (a : Switch A q Z) (h : Filtered g g A) : Allowed g g Z := by
  obtain ⟨W,X,Y,V,l,w,x,y,v,t,rfl⟩ := a
  exact (((w.supp.allowed h).mul (x.supp.allowed h)).mul (y.supp.allowed h)).mul
    (v.supp.allowed h)

end WilliamsSSE.Paper.Comparison
end
