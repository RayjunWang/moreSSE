import Paper.OrderRegular
import Paper.CornerImages
import Paper.CornerSelect
import Mathlib.RingTheory.Nilpotent.Basic

/-! # Maps of localized rings and lifting units modulo a nil ideal -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.OrderLocalization
open Corner Module
variable {E F : Type} [Ring E] [Ring F] {Λ : Subring E} {Ω : Subring F} {z : E}
  {π : E →+* F} {h : ℕ} {a : Central Λ z} {b : Central Ω (π z)}

def push (a : Central Λ z) (b : Central Ω (π z)) (q : Reduction Λ Ω π z h) :
    ringAt a →+* ringAt b where
  toFun x := ⟨π x.val,q.inside x.property⟩
  map_zero' := Subtype.ext (map_zero π)
  map_one' := Subtype.ext (map_one π)
  map_add' x y := Subtype.ext (map_add π x.val y.val)
  map_mul' x y := Subtype.ext (map_mul π x.val y.val)

def down (a : Central Λ z) (b : Central Ω (π z)) (q : Reduction Λ Ω π z h) :
    (ringAt a)ˣ →* (ringAt b)ˣ :=
  Units.map (push a b q).toMonoidHom

theorem down_val (q : Reduction Λ Ω π z h) (u : (ringAt a)ˣ) :
    (down a b q u).val.val = π u.val.val := rfl

theorem near_one (q : Reduction Λ Ω π z h) {x : ringAt a}
    (p : push a b q x=1) : IsUnit x := by
  have n : IsNilpotent (x-1) := by
    refine ⟨h,Subtype.ext ?_⟩
    change (x.val-1)^h=0
    have f : π x.val = 1 := congrArg Subtype.val p
    exact q.nil _ (by rw [map_sub,f,map_one,sub_self])
  simpa only [add_sub_cancel] using n.isUnit_one_add

theorem left_right {R : Type} [Monoid R] {x y : R} (u : IsUnit (x*y))
    (v : IsUnit (y*x)) : IsUnit x := by
  obtain ⟨l,p⟩ := v.exists_left_inv
  obtain ⟨r,t⟩ := u.exists_right_inv
  have pl : (l*y)*x=1 := by rw [mul_assoc,p]
  have tr : x*(y*r)=1 := by rw [← mul_assoc,t]
  have w : l*y = y*r := by
    calc
      _ = l*y*(x*(y*r)) := by rw [tr,mul_one]
      _ = _ := by rw [← mul_assoc,pl,one_mul]
  exact ⟨⟨x,y*r,tr,w ▸ pl⟩,rfl⟩

end WilliamsSSE.Paper.OrderLocalization
end
