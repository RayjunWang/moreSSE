import Paper.CornerSearch
import Paper.CornerClock

/-! # The localized ring and its principal projective summands -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.OrderLocalization
open WilliamsSSE.Order Corner
variable {E : Type} [Ring E] {Λ : Subring E} {e f x y z : E}

/-- An ambient order with a central denominator. -/
structure Central (Λ : Subring E) (z : E) : Prop where
  mem : z ∈ Λ
  comm : ∀ x, Commute z x
  unit : IsUnit z

variable (a : Central Λ z)

def ringAt (a : Central Λ z) : Subring E where
  carrier := {x | Inside Λ z x}
  zero_mem' := ⟨0,by simp⟩
  one_mem' := ⟨0,by simp⟩
  neg_mem' := by
    rintro x ⟨m,h⟩
    exact ⟨m,by rw [mul_neg]; exact Λ.neg_mem h⟩
  add_mem' := by
    rintro x y ⟨m,h⟩ ⟨n,g⟩
    exact ⟨max m n,At.add (At.mono a.mem h (le_max_left _ _))
      (At.mono a.mem g (le_max_right _ _))⟩
  mul_mem' := fun h g => Inside.mul a.comm h g

theorem embed (p : x ∈ Λ) : x ∈ ringAt a := ⟨0,At.integral p⟩

theorem inverse_mem (p : z*y = 1) : y ∈ ringAt a :=
  ⟨1,by rw [pow_one,p]; exact Λ.one_mem⟩

theorem fractions (p : z*y=1) : x ∈ ringAt a ↔ ∃ n : ℕ, ∃ w ∈ Λ, x=w*y^n := by
  have h (n : ℕ) : z^n*y^n=1 := by rw [← (a.comm y).mul_pow,p,one_pow]
  constructor
  · rintro ⟨n,u⟩
    exact ⟨n,z^n*x,u,by rw [((a.comm x).pow_left _).eq,mul_assoc,h,mul_one]⟩
  · rintro ⟨n,w,hw,rfl⟩
    exact (ringAt a).mul_mem (embed a hw) ((ringAt a).pow_mem (inverse_mem a p) n)

def summand (O : Subring E) (e : E) : Submodule O O where
  carrier := {x | x.val*e=x.val}
  zero_mem' := zero_mul _
  add_mem' := by
    intro x y h k
    change (x.val+y.val)*e=x.val+y.val
    exact (add_mul _ _ _).trans (congrArg₂ (·+·) h k)
  smul_mem' := by
    intro c x h
    change c.val*x.val*e=c.val*x.val
    rw [mul_assoc]
    exact congrArg (c.val * ·) h

variable {O : Subring E}

theorem fixed (x : summand O e) : x.val.val * e = x.val.val := x.property

def idem (he : e ∈ O) (p : e*e=e) : summand O e := ⟨⟨e,he⟩,p⟩

theorem mem_iff (he : e ∈ O) (p : e*e=e) (x : O) :
    x ∈ summand O e ↔ ∃ w : O, x = w * (⟨e,he⟩:O) := by
  constructor
  · intro h
    exact ⟨x,Subtype.ext (fixed (⟨x,h⟩:summand O e)).symm⟩
  · rintro ⟨w,rfl⟩
    change w.val*e*e=w.val*e
    rw [mul_assoc,p]

end WilliamsSSE.Paper.OrderLocalization
end
