import Paper.OrderDescent

/-! # Every localized lift of a quotient unit is a unit -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.OrderLocalization
open Corner Module
variable {E F : Type} [Ring E] [Ring F] {Λ : Subring E} {Ω : Subring F} {z : E}
  {π : E →+* F} {h : ℕ} {a : Central Λ z} {b : Central Ω (π z)}

theorem onto (q : Reduction Λ Ω π z h) (a : Central Λ z) (b : Central Ω (π z)) :
    Function.Surjective (push a b q) := by
  intro y
  obtain ⟨k,p⟩ := show Inside Ω (π z) y.val from y.property
  have e : WilliamsSSE.Order.Arrow (π 1) (π 1) y.val := by
    rw [map_one]
    exact ⟨one_mul _,mul_one _⟩
  obtain ⟨x,_,r,w⟩ := q.lift_one (whole a) (whole a) e p
  exact ⟨⟨x,⟨k,w⟩⟩,Subtype.ext r⟩

theorem lift_unit (q : Reduction Λ Ω π z h) {x : ringAt a}
    {v : (ringAt b)ˣ} (p : π x.val = v.val.val) :
    ∃ u : (ringAt a)ˣ, u.val=x ∧ down a b q u=v := by
  have u : push a b q x=v.val := Subtype.ext p
  obtain ⟨y,hy⟩ := onto q a b v.inv
  have f := left_right
    (near_one (a:=a) (b:=b) q (x:=x*y) (by rw [map_mul,u,hy,v.val_inv]))
    (near_one (a:=a) (b:=b) q (x:=y*x) (by rw [map_mul,u,hy,v.inv_val]))
  obtain ⟨g,rfl⟩ := f
  exact ⟨g,rfl,Units.ext u⟩

end WilliamsSSE.Paper.OrderLocalization
end
