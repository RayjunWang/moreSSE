import Paper.UpperKeep

/-! # Comparing upper triangular words with their diagonal parts -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Upper
open Williams Williams.Restriction Williams.Restriction.Stable
open Williams.Congruence Williams.Congruence.Slots Williams.Congruence.Character
open Williams.Restriction.Truncation WilliamsSSE.Bridge
open WilliamsSSE.Joint (even odd separate pack slots diagBlock)
variable {R S : Type} [CommRing R] [CommRing S] {i j k l : ℕ}
  {z y u v : St R}

def Over (z u : St R) := ∃ a x y, Cross a ∧ z=a*u ∧ u=pack x y

theorem pack_mul (x y a b : St R) : pack x y * pack a b = pack (x*a) (y*b) := by
  rw [pack,pack,pack,map_mul,map_mul,(Joint.commute x b).mul_mul_mul_comm]

theorem pack_inv (x y : St R) : (pack x y)⁻¹=pack x⁻¹ y⁻¹ := by
  rw [pack,pack,map_inv,map_inv,mul_inv_rev,(Joint.commute x y).inv_left.inv_right.eq]

theorem pack_map (f : R →+* S) (x y : St R) :
    push f (pack x y) = pack (push f x) (push f y) := by
  rw [pack,pack,map_mul,move_push,move_push]

theorem Rectangle.map {s : Set (ℕ × ℕ)} (h : Rectangle s z) (f : R →+* S) :
    Rectangle s (push f z) := by
  induction h with
  | one => rw [map_one];exact .one
  | elem h a => rw [push_root];exact .elem h _
  | mul _ _ a b => rw [map_mul]; exact a.mul b

namespace Over

theorem mul (a : Over z y) (b : Over u v) : Over (z*u) (y*v) := by
  obtain ⟨c,x,m,h,rfl,rfl⟩ := a
  obtain ⟨s,d,n,t,rfl,rfl⟩ := b
  obtain ⟨f,g,w⟩ := packedKeeps x m t
  refine ⟨_,_,_,h.mul g,?_,pack_mul _ _ _ _⟩
  rw [mul_assoc c,← mul_assoc _ s,w,mul_assoc f,mul_assoc c]

theorem inv (a : Over z y) : Over z⁻¹ y⁻¹ := by
  obtain ⟨c,x,m,h,rfl,rfl⟩ := a
  obtain ⟨f,g,w⟩ := packedKeeps x⁻¹ m⁻¹ h.inverse
  exact ⟨_,_,_,g,by rw [mul_inv_rev,pack_inv,w],pack_inv _ _⟩

theorem map (a : Over z y) (f : R →+* S) : Over (push f z) (push f y) := by
  obtain ⟨c,x,m,h,rfl,rfl⟩ := a
  exact ⟨_,_,_,h.map f,map_mul _ _ _,pack_map _ _ _⟩

theorem rigid (a : Over z y) (l : project z=1) (r : project y=1) : z=y := by
  obtain ⟨c,_,_,h,rfl,_⟩ := a
  rw [map_mul,r,mul_one] at l
  rw [h.injective l,one_mul]

end Over

end WilliamsSSE.Paper.Upper
end
