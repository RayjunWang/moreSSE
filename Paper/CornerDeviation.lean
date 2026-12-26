import Paper.CornerReduction

/-! # Additive coordinates of the localized kernel on successive layers -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Corner
open WilliamsSSE.Order
variable {E F : Type} [Ring E] [Ring F] {Λ : Subring E} {Ω : Subring F}
  {e f g x y z t : E} {n m k j h : ℕ} {π : E →+* F}
variable {O : Object Λ z e} {u v : Loop O} {I : Ideal E}
  {P : Subgroup (Loop O)}

def dev (u : Loop O) := u.val.forward - e

theorem dev_one (O : Object Λ z e) : dev (1 : Loop O) = 0 := sub_self e

theorem dev_arrow (u : Loop O) : Arrow e e (dev u) :=
  u.val.src.sub ⟨O.idemp,O.idemp⟩

theorem dev_inside (p₀ : z ∈ Λ) (u : Loop O) : Inside Λ z (dev u) := by
  obtain ⟨i,p⟩ := u.val.start
  exact ⟨i,At.sub (show At Λ z i u.val.forward from p)
    ((At.integral O.mem).mono p₀ (Nat.zero_le i))⟩

theorem dev_mul (u v : Loop O) : dev (u*v) = dev u + dev v + dev v*dev u := by
  change v.val.forward*u.val.forward-e = u.val.forward-e + (v.val.forward-e) +
    (v.val.forward-e)*(u.val.forward-e)
  rw [sub_mul,mul_sub,mul_sub,v.val.src.dst,u.val.src.src,O.idemp]
  abel

theorem dev_diff (u v : Loop O) : dev (u*v⁻¹) = v.val.back * (dev u - dev v) := by
  change v.val.back * u.val.forward - e =
    v.val.back * (u.val.forward-e-(v.val.forward-e))
  rw [sub_sub_sub_cancel_right,mul_sub,v.val.right]

theorem dev_inv (p : dev u ∈ I^n) : dev u⁻¹ ∈ I^n := by
  have q := dev_diff (1:Loop O) u
  rw [one_mul,dev_one,zero_sub] at q
  rw [q]
  exact Ideal.mul_mem_left _ _ ((I^n).neg_mem p)

theorem lower (p : x ∈ I^(n+1)) : x ∈ I^n :=
  Ideal.pow_le_pow_right (Nat.le_succ _) p

theorem dev_pow (p : 1 ≤ n) (a : dev u ∈ I^n) (k : ℕ) :
    dev (u^k) ∈ I^n ∧ dev (u^k) - k • dev u ∈ I^(n+1) := by
  induction k with
  | zero => simp [dev_one]
  | succ k ih =>
    have q := deeper p a ih.1
    rw [pow_succ,dev_mul,add_smul,one_smul]
    refine ⟨(I^n).add_mem ((I^n).add_mem ih.1 a) (lower q),?_⟩
    rw [show dev (u^k)+dev u+dev u*dev (u^k)-(k • dev u+dev u) =
      (dev (u^k)-k • dev u)+dev u*dev (u^k) by abel]
    exact (I^(n+1)).add_mem ih.2 q

end WilliamsSSE.Paper.Corner
end
