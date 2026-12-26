import Paper.HashMass

/-! # Smoothing a high-entropy part of a finite distribution -/
set_option autoImplicit false
noncomputable section
namespace SSEID.Hill
open Game Binding Finset
open scoped Classical
variable {X Y U V J : Type} [Fintype X] [Fintype Y] [Fintype U] [Fintype V] [Fintype J]
   {m n k d t : ℕ}
variable [Nonempty X]

theorem mass_range (g : X → Prop) : 0 ≤ mass g ∧ mass g ≤ 1 :=
  avg_range (fun _ => hit_bounds _)

def distance (g : X → Prop) (v : X → Vec k) (y : Vec k) :=
  hist g v y - mass g / (2:ℚ)^k

omit [Nonempty X] in
theorem variance_id (g : X → Prop) (v : X → Vec k) :
    (∑ y, distance g v y ^ 2) =
    (∑ y, hist g v y ^ 2) - mass g * (mass g * (1 / (2:ℚ)^k)) := by
  have a := hist_mass g v
  simp only [distance,sub_sq,sum_add_distrib,sum_sub_distrib,← sum_mul,
    ← mul_sum,a,sum_const,card_univ,vec_card,nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat]
  field_simp
  ring

theorem restricted_sum (g : X → Prop) (v : X → Vec n) (k : ℕ) {h : ℚ}
    (hp : 0 ≤ h) (a : ∀ x, g x → Atom v x ≤ h) :
    avg (fun D : Mask n k => ∑ y, (hist g (fun x => toe (k:=k) D (v x)) y)^2) ≤
      h + mass g * (mass g * (1 / (2:ℚ)^k)) := by
  simp only [hist_square]
  rw [avg_swap]
  let c := mass g * (1 / (2:ℚ)^k)
  calc
    _ ≤ avg (fun x => hit (g x) * (h+c)) := by
      apply avg_le
      intro x
      rw [avg_mul]
      by_cases p : g x
      · apply mul_le_mul_of_nonneg_left _ (hit_bounds _).1
        exact (hash_at g v x k).trans (add_le_add (a x p) le_rfl)
      rw [hit_neg p,zero_mul,zero_mul]
    _ = mass g * (h+c) := right_avg _ _
    _ ≤ _ := by
      rw [mul_add]
      exact add_le_add (mul_le_of_le_one_left hp (mass_range g).2) le_rfl

theorem variance_le (g : X → Prop) (v : X → Vec n) (k : ℕ) {h : ℚ}
    (hp : 0 ≤ h) (a : ∀ x, g x → Atom v x ≤ h) :
    avg (fun D : Mask n k => ∑ y, (distance g (fun x => toe (k:=k) D (v x)) y)^2) ≤ h := by
  simp only [variance_id,avg_sub,avg_const]
  exact sub_le_iff_le_add.mpr (restricted_sum g v k hp a)

omit [Nonempty X] in
theorem distance_test (g : X → Prop) (v : X → Vec k) (T : Vec k → ℚ) :
    avg (fun x => hit (g x) * T (v x)) - mass g * avg T =
    ∑ y, distance g v y * T y := by
  simp only [distance,sub_mul,sum_sub_distrib,hist_test,← mul_sum]
  rw [avg_value T,vec_card,Nat.cast_pow,Nat.cast_ofNat]
  ring

theorem scalar_loss (r : ℚ) (a : 0 < r) (d t : ℚ) (b : 0 ≤ t ∧ t ≤ 1) :
    |d * t| ≤ r*d^2 + 1/r := by
  have u : t^2 ≤ 1 := by nlinarith
  rw [abs_le]
  constructor
  · have w : -(d*t) ≤ r*d^2 + 1/r := by
      rw [← sub_le_iff_le_add',le_div_iff₀ a]
      nlinarith [sq_nonneg (2*r*d+t)]
    linarith
  rw [← sub_le_iff_le_add',le_div_iff₀ a]
  nlinarith [sq_nonneg (2*r*d-t)]

end SSEID.Hill
end
