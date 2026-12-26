import Paper.RenewalOrder

/-! # Positivity of the inverse of 1+xᵈ in the stationary module -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Renewal
open Williams WilliamsSSE.Bridge Polynomial Finset
variable {h k m d i : ℕ} {p : ℕ → ℕ} {f : Z}

variable {R : Type} [CommRing R] {S : Subsemiring R} {x z : R}

theorem recurrence (e : (1+x^d)*z = 1) : x^(d+d)*z+(1-x^d) = z := by
  rw [pow_add]
  linear_combination (x^d-1) * e

theorem shift_bound (a : x ∈ S) (b : 1-x ∈ S) (hd : 0 < d)
    (e : (1+x^d)*z = 1) (u : z+(k:R) ∈ S) (h : ℕ) :
    z+(k:R)*x^h ∈ S := by
  induction h with
  | zero => simpa using u
  | succ h ih =>
    have r := S.add_mem (S.mul_mem (S.pow_mem a (d+d)) ih) (one_sub_power a b d)
    have t := S.mul_mem (natural_mem S k)
      (power_sub a b (show h+1 ≤ d+d+h by omega))
    convert S.add_mem r t using 1
    rw [pow_add _ (d+d) h]
    linear_combination -(recurrence e)

theorem reduce_bound (a : x ∈ S) (b : 1-x ∈ S)
    (q : 1-x^d-x^h ∈ S) (e : (1+x^d)*z = 1) (k : ℕ)
    (u : z+(k:R)*x^h ∈ S) : z ∈ S := by
  induction k with
  | zero => simpa using u
  | succ k ih =>
    apply ih
    have r := S.add_mem (S.mul_mem (S.pow_mem a (d+d)) u) q
    have v := S.mul_mem (natural_mem S (k+1))
      (power_sub a b (show h ≤ d+d+h by omega))
    convert S.add_mem r v using 1
    rw [pow_add _ (d+d) h,Nat.cast_succ]
    linear_combination -(recurrence e)

theorem invert_positive {S : Subsemiring (Space f)} {y : Space f} (a : red f X ∈ S)
    (q : 1-red f X-red f X^h ∈ S) (hd : 0 < d)
    (e : red f (unitPoly d) * y = 1) : y ∈ S := by
  let x := red f X
  have b : 1-x ∈ S := by simpa [x] using S.add_mem q (S.pow_mem a h)
  have r : 1-x^d-x^h ∈ S := by
    have w := power_sub a b hd
    rw [pow_one] at w
    exact (show 1-x^d-x^h = 1-x-x^h+(x-x^d) by ring).symm ▸ S.add_mem q w
  rw [unitPoly,map_add,map_one,map_pow] at e
  obtain ⟨n,u⟩ := lower_bound a b y
  exact reduce_bound a b r e n (shift_bound a b hd e u h)

end WilliamsSSE.Paper.Renewal
end
