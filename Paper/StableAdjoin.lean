import Paper.StableProjection

/-! # Adjoining the stable projection to the integral order -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.StableOrder
open Module WilliamsSSE.Order
variable {E F : Type} [Ring E] [Ring F] {Λ : Subring E}
  {P Q t u x y : E} {m n k j q : ℕ}

theorem Projection.split_mul (p : Projection t P n) (x y u v : E) :
    (x+P*y)*(u+P*v)=x*u+P*(x*v+y*u+y*v) := by
  have l (y : E) : P*y*P=P*y := by rw [mul_assoc,← (p.central y).eq,← mul_assoc,p.fixed]
  rw [add_mul,mul_add,mul_add,← mul_assoc,← (p.central x).eq,← mul_assoc (P*y) P,l]
  simp only [mul_assoc,mul_add,add_assoc]

def adjoin (Λ : Subring E) (p : Projection t P n) : Subring E where
  carrier := {a | ∃ x ∈ Λ, ∃ y ∈ Λ, a=x+P*y}
  zero_mem' := ⟨0,Λ.zero_mem,0,Λ.zero_mem,by simp⟩
  one_mem' := ⟨1,Λ.one_mem,0,Λ.zero_mem,by simp⟩
  add_mem' := by
    rintro _ _ ⟨x,h,y,q,rfl⟩ ⟨u,j,v,k,rfl⟩
    exact ⟨x+u,Λ.add_mem h j,y+v,Λ.add_mem q k,by rw [mul_add,add_add_add_comm]⟩
  neg_mem' := by
    rintro _ ⟨x,h,y,q,rfl⟩
    exact ⟨-x,Λ.neg_mem h,-y,Λ.neg_mem q,by rw [mul_neg,neg_add]⟩
  mul_mem' := by
    rintro _ _ ⟨x,h,y,q,rfl⟩ ⟨u,j,v,k,rfl⟩
    exact ⟨x*u,Λ.mul_mem h j,_,Λ.add_mem (Λ.add_mem (Λ.mul_mem h k) (Λ.mul_mem q j))
      (Λ.mul_mem q k),p.split_mul x y u v⟩

theorem includes (p : Projection t P n) (Λ : Subring E) : Λ ≤ adjoin Λ p :=
  fun x h => ⟨x,h,0,Λ.zero_mem,by simp⟩

theorem projection_mem (p : Projection t P n) (Λ : Subring E) : P ∈ adjoin Λ p :=
  ⟨0,Λ.zero_mem,1,Λ.one_mem,by simp⟩

theorem clock_mem (p : Projection t P n) (h : t ∈ Λ) : clock t P ∈ adjoin Λ p := by
  have g := projection_mem p Λ
  exact (adjoin Λ p).add_mem ((adjoin Λ p).mul_mem (includes p Λ h) g)
    ((adjoin Λ p).sub_mem (adjoin Λ p).one_mem g)

theorem Projection.clock_comm (p : Projection t P n) (x : E) : Commute (clock t P) x :=
  ((p.time x).mul_left (p.central x)).add_left ((Commute.one_left x).sub_left (p.central x))

end WilliamsSSE.Paper.StableOrder
end
