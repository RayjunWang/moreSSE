import Paper.AffineWhole

/-! # Extracting the translation and an additive automorphism -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.AffineLabels
open Williams Williams.Components Matrix Stationary _root_.WilliamsSSE.Paper.Joint
open WilliamsSSE.Signed (Mat)
variable {I J D : Type} [Fintype I] [Fintype J] [Fintype D]
    [DecidableEq I] [DecidableEq J] [DecidableEq D] {m n p k d q N K i j : ℕ}
    {A : Matrix I I ℕ} {B : Matrix J J ℕ} {C : Matrix D D ℕ}
    {U : Matrix I J ℕ} {V : Matrix J I ℕ} {R : Matrix J D ℕ} {S : Matrix D J ℕ}
    {g : I → ℕ} {h : J → ℕ}
variable {P Q : Matrix I I ℕ} {c : Labels A} {x y z w : Mark A}
variable {G E : Type} [AddCommGroup G]

def IsAffine (p : Equiv.Perm G) := ∃ l : G ≃+ G, ∀ x, p x = l x + p 0

theorem affine_iff (p : Equiv.Perm G) :
    IsAffine p ↔ ∀ x y z w, x+y=z+w → p x+p y=p z+p w := by
  constructor
  · rintro ⟨l,e⟩ x y z w h
    have u : l x + l y = l z + l w := by rw [← map_add,h,map_add]
    rw [e x,e y,e z,e w,add_add_add_comm,u,add_add_add_comm]
  intro h
  let t : Equiv.Perm G := p.trans (Equiv.addRight (-p 0))
  have l (x y : G) : t (x+y)=t x+t y := by
    have e := h (x+y) 0 x y (add_zero _)
    change p (x+y)+ -p 0 = (p x+ -p 0)+(p y+ -p 0)
    rw [add_add_add_comm,← e]
    abel
  let f : G ≃+ G := ⟨t,l⟩
  refine ⟨f,fun x => ?_⟩
  change p x=p x+ -p 0+p 0
  rw [add_assoc,neg_add_cancel,add_zero]

theorem affine (r : Recurrent A) {p : Equiv.Perm (canonical r).G}
    (h : p ∈ (canonical r).c.actionGroup) : IsAffine p := by
  obtain ⟨_,_,_,s,h⟩ := h
  apply (affine_iff p).mpr
  intro a b d e
  obtain ⟨x,rfl⟩ := (canonical r).c.onto a
  obtain ⟨y,rfl⟩ := (canonical r).c.onto b
  obtain ⟨z,rfl⟩ := (canonical r).c.onto d
  obtain ⟨w,rfl⟩ := (canonical r).c.onto e
  rw [h,h,h,h]
  exact natural r s x y z w

end WilliamsSSE.Paper.AffineLabels
end
