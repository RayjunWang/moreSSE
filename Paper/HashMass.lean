import Paper.FiniteAverages

/-! # Collision accounting for a restricted distribution -/
set_option autoImplicit false
noncomputable section
namespace SSEID.Hill
open Game Binding Finset
open scoped Classical
variable {X Y U V J : Type} [Fintype X] [Fintype Y] [Fintype U] [Fintype V] [Fintype J]
   {m n k d t : ℕ}

abbrev Mask (n k : ℕ) := Vec (k+n-1)

def mass (g : X → Prop) := avg (fun x => hit (g x))
def hist (g : X → Prop) (v : X → Y) (y : Y) :=
  avg (fun x => hit (g x) * hit (v x = y))

omit [Fintype Y] in
theorem hist_apply (g : X → Prop) (v : X → Y) (y : Y) :
    hist g v y = avg (fun x => hit (g x) * hit (v x = y)) := rfl

theorem hist_test (g : X → Prop) (v : X → Y) (T : Y → ℚ) :
    ∑ y, hist g v y * T y = avg (fun x => hit (g x) * T (v x)) := by
  simp only [hist,← right_avg,← avg_sum]
  apply avg_congr
  intro x
  simp [hit,mul_ite,ite_mul]

theorem hist_mass (g : X → Prop) (v : X → Y) :
    ∑ y, hist g v y = mass g := by simpa [mass] using hist_test g v (fun _ => 1)

theorem hist_square (g : X → Prop) (v : X → Y) :
    ∑ y, (hist g v y)^2 =
      avg (fun x => hit (g x) * avg (fun z => hit (g z) * hit (v z = v x))) := by
  simp only [sq]
  exact hist_test g v _

theorem collision (x y : Vec n) (k : ℕ) :
    avg (fun D : Mask n k => hit (toe (k:=k) D x = toe D y)) ≤
      hit (x=y) + 1/(2:ℚ)^k := by
  by_cases h : x = y
  · rw [hit_pos h]
    exact (avg_bound (fun _ => (hit_bounds _).2)).trans (le_add_of_nonneg_right (by positivity))
  rw [hit_neg h,zero_add]
  have a := toe_uniform (x-y) (sub_ne_zero.mpr h) (fun v : Vec k => hit (v=0))
  simp only [toe_sub,sub_eq_zero] at a
  exact le_of_eq (a.trans (by rw [avg_self,vec_card,Nat.cast_pow,Nat.cast_ofNat]))

def Atom (v : X → Y) (x : X) := avg (fun z => hit (v z = v x))

theorem hash_at (g : X → Prop) (v : X → Vec n) (x : X) (k : ℕ) :
    avg (fun D : Mask n k => hist g (fun x => toe (k:=k) D (v x)) (toe D (v x))) ≤
    Atom v x + mass g * (1 / (2:ℚ)^k) := by
  unfold hist Atom mass
  rw [avg_swap,← right_avg,← avg_add]
  apply avg_le
  intro z
  rw [avg_mul]
  have a := mul_le_mul_of_nonneg_left (collision (v z) (v x) k) (hit_bounds (g z)).1
  rw [mul_add] at a
  exact a.trans (add_le_add (mul_le_of_le_one_left (hit_bounds _).1 (hit_bounds _).2) le_rfl)

end SSEID.Hill
end
