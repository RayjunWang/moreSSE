import Paper.RenewalCone

/-! # Order estimates for a contracting positive element -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Renewal
open Williams WilliamsSSE.Bridge Polynomial Finset
variable {h k m d i : ℕ} {p : ℕ → ℕ} {f : Z}

variable {R : Type} [CommRing R] {S : Subsemiring R} {x : R}

theorem one_sub_power (a : x ∈ S) (b : 1-x ∈ S) (n : ℕ) :
    1-x^n ∈ S := by
  induction n with
  | zero => rw [pow_zero,sub_self]; exact S.zero_mem
  | succ n ih =>
    rw [show 1-x^(n+1) = (1-x^n)+x^n*(1-x) by ring]
    exact S.add_mem ih (S.mul_mem (S.pow_mem a _) b)

theorem power_sub (a : x ∈ S) (b : 1-x ∈ S) (e : h ≤ k) :
    x^h-x^k ∈ S := by
  have z := S.mul_mem (S.pow_mem a h) (one_sub_power a b (k-h))
  rwa [mul_sub,mul_one,← pow_add,Nat.add_sub_of_le e] at z

theorem lower_bound {S : Subsemiring (Space f)} (a : red f X ∈ S)
    (b : 1-red f X ∈ S) (z : Space f) : ∃ n : ℕ, z+n ∈ S := by
  obtain ⟨p,rfl⟩ := surjective f z
  induction p using Polynomial.induction_on with
  | C c =>
    have e : C c + (c.natAbs : Z) = ((c+c.natAbs).toNat : Z) := by
      rw [← map_natCast (C : ℤ →+* Z),← map_add,
        ← map_natCast (C : ℤ →+* Z),Int.toNat_of_nonneg (by omega)]
    refine ⟨c.natAbs,?_⟩
    rw [← map_natCast (red f),← map_add,e,map_natCast]
    exact natural_mem _ _
  | add p q ih ik =>
    obtain ⟨n,u⟩ := ih
    obtain ⟨m,v⟩ := ik
    refine ⟨n+m,?_⟩
    rw [map_add,Nat.cast_add,add_add_add_comm]
    exact S.add_mem u v
  | monomial n c ih =>
    obtain ⟨l,u⟩ := ih
    refine ⟨l,?_⟩
    rw [pow_succ,← mul_assoc,map_mul]
    convert S.add_mem (S.mul_mem u a) (S.mul_mem (natural_mem S l) b) using 1
    ring

end WilliamsSSE.Paper.Renewal
end
