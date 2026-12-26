import Paper.InnerBit

/-! # The exact cost of forgetting a short conditional history -/
set_option autoImplicit false
noncomputable section
namespace SSEID.Hill
open Game Binding Finset
open scoped Classical
variable {X Y U V J : Type} [Fintype X] [Fintype Y] [Fintype U] [Fintype V] [Fintype J]
   {m n k d t : ℕ}
open scoped BigOperators

def multiplicity (f : X → Y) (y : Y) := (univ.filter (fun x => f x = y)).card

def eligible (f : X → Y) (i : ℕ) (x : X) : Prop :=
  2^i ≤ 2 * multiplicity f (f x)

omit [Fintype Y] in
theorem multiplicity_sum (f : X → Y) (y : Y) :
    (multiplicity f y : ℚ) = ∑ x, hit (f x = y) := by
  simp [hit,multiplicity]

omit [Fintype Y] in
theorem multiplicity_pos (f : X → Y) (x : X) :
    0 < multiplicity f (f x) := card_pos.mpr ⟨x,mem_filter.mpr ⟨mem_univ _,rfl⟩⟩

omit [Fintype Y] in
theorem fibre_indicator (f : X → Y) (g : Y → X) :
    avg (fun x => (multiplicity f (f x):ℚ) * hit (g (f x) = x)) =
      avg (fun x => hit (f (g (f x)) = f x)) := by
  simp only [avg_value,multiplicity_sum,sum_mul]
  rw [sum_comm]
  congr 1
  refine sum_congr rfl ?_
  intro y _
  calc
    _ = ∑ x, hit (f (g (f y)) = f y) * hit (g (f y) = x) := by
      refine sum_congr rfl ?_
      intro x _
      by_cases e : f y = f x
      · rw [← e]
        by_cases h : g (f y) = x
        · rw [h,← e,hit_pos rfl]
        rw [hit_neg h,mul_zero,mul_zero]
      rw [hit_neg e,zero_mul]
      by_cases h : g (f y) = x
      · rw [h,hit_neg (Ne.symm e),zero_mul]
      rw [hit_neg h,mul_zero]
    _ = _ := by simp [hit, mul_ite]

omit [Fintype Y] in
theorem fibre_loss (f : X → Y) (b : X → Vec k) (g : Y → Vec k → X) :
    avg (fun x => hit (eligible f k x)*hit (g (f x) (b x) = x)) ≤
      2 * avg (fun v => avg (fun x => hit (f (g (f x) v) = f x))) := by
  have q (v : Vec k) := fibre_indicator f (fun y => g y v)
  simp only [← q]
  rw [avg_swap,← avg_mul]
  apply avg_le
  intro x
  rw [avg_mul]
  by_cases h : eligible f k x
  · rw [hit_pos h,one_mul]
    have r : (2:ℚ)^k ≤ 2 * multiplicity f (f x) := by exact_mod_cast (show 2^k ≤ _ from h)
    let H := fun v => hit (g (f x) v = x)
    have s : H (b x) / (2:ℚ)^k ≤ avg H := by
      have a : H (b x) / Fintype.card (Vec k) ≤ avg H := by
        rw [← avg_weight]
        exact avg_le fun v => mul_le_of_le_one_left (hit_bounds _).1 (hit_bounds _).2
      simpa only [vec_card,Nat.cast_pow,Nat.cast_ofNat] using a
    change H (b x) ≤ 2 * (_ * avg H)
    rw [← mul_assoc]
    exact ((div_le_iff₀ (by positivity : (0:ℚ)<2^k)).mp s).trans
      (by rw [mul_comm (avg H)]; exact mul_le_mul_of_nonneg_right r (avg_nonneg fun _ => (hit_bounds _).1))
  rw [hit_neg h,zero_mul]
  exact mul_nonneg (by norm_num) (mul_nonneg (by positivity) (avg_nonneg fun _ => (hit_bounds _).1))

end SSEID.Hill
end
