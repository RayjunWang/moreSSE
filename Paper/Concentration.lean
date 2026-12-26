import Paper.Tilt

/-! # Concentration with polynomially many independent trials -/
set_option autoImplicit false
noncomputable section
namespace SSEID.Hill
open Game Binding Finset
open scoped Classical
variable {X Y U V J : Type} [Fintype X] [Fintype Y] [Fintype U] [Fintype V] [Fintype J]
   {m n k d t : ℕ}
variable [Nonempty X]

def trials (r : ℕ) := 128*r^5

abbrev Batch (r : ℕ) (X : Type) := Fin (trials r) → X
def weight (u : X → ℕ) := avg (fun x => (u x:ℚ))

def Typical (r : ℕ) (u : X → ℕ) (x : Batch r X) : Prop :=
  (trials r : ℚ) * weight u ≤ (∑ j, (u (x j):ℚ)) + 32 * r^4

def width (r : ℕ) (u : X → ℕ) := ⌊(trials r:ℚ) * weight u⌋₊ - 64*r^4

theorem weight_bounds (u : X → ℕ) (p : ∀ x, u x ≤ n) :
    0 ≤ weight u ∧ weight u ≤ n :=
  ⟨avg_nonneg fun _ => by positivity,avg_bound fun x => by exact_mod_cast p x⟩

omit [Nonempty X] in
theorem slack (u : X → ℕ) (x : Batch n X) (p : 0 < width n u) (h : Typical n u x) :
    width n u + 2*n ≤ ∑ j, u (x j) := by
  unfold width at *
  have a : 0 ≤ (trials n:ℚ)*weight u := mul_nonneg (by positivity)
    (avg_nonneg fun _ => by positivity)
  have b := (Nat.floor_le a).trans h
  have d : ⌊(trials n:ℚ)*weight u⌋₊ ≤ (∑ j, u (x j)) + 32*n^4 := by exact_mod_cast b
  have e : n ≤ n^4 := Nat.le_self_pow (by decide) n
  omega

theorem centered (u : X → ℕ) (r : ℚ) :
    avg (fun x => r * (weight u - (u x:ℚ))) = 0 := by
  rw [avg_mul,avg_sub,avg_const]
  unfold weight
  rw [sub_self,mul_zero]

theorem tilt_eq {x : ℚ} (h : 0 < x) :
    x = 1/(16*x^3)*(32*x^4) - 128*x^5*(2*(1/(16*x^2))^2) := by
  field_simp
  ring

theorem tilt_range {x y z : ℚ} (h : 1 ≤ x) (b : 0 ≤ y ∧ y ≤ x) (m : 0 ≤ z ∧ z ≤ x) :
    |1/(16*x^3)*(y-z)| ≤ 1/(16*x^2) := by
  have u : 0 < x := by linarith
  rw [abs_mul,abs_of_pos (by positivity : 0 < 1/(16*x^3))]
  have w : |y-z| ≤ x := abs_le.mpr (by constructor <;> linarith)
  refine (mul_le_mul_of_nonneg_left w (by positivity : 0 ≤ 1/(16*x^3))).trans_eq ?_
  field_simp

theorem tilt_small {x : ℚ} (h : 1 ≤ x) : 1/(16*x^2) ≤ 1/2 := by
  have u : 0 < x := by linarith
  rw [div_le_iff₀ (by positivity : 0 < 16*x^2)]
  nlinarith


theorem tail (u : X → ℕ) (p : ∀ x, u x ≤ n) (h : 0 < n) :
    mass (fun x => ¬ Typical n u x) ≤ 1/(2:ℚ)^n := by
  let t := 1/(16*(n:ℚ)^3)
  let c := 1/(16*(n:ℚ)^2)
  have hn : (1:ℚ) ≤ n := by exact_mod_cast h
  have np : (0:ℚ) < n := by positivity
  have ht : 0 < t := by unfold t; positivity
  have r (x : X) : |t*(weight u - (u x:ℚ))| ≤ c :=
    tilt_range hn (weight_bounds u p) ⟨by positivity,by exact_mod_cast p x⟩
  refine product_tail (J:=Fin (trials n)) (t:=n) (fun x => t * (weight u - (u x:ℚ)))
    (fun x => ¬ Typical n u x) c r (tilt_small hn) (centered u t) ?_
  intro x nx
  rw [sum_sub_distrib,← mul_sum,sum_sub_distrib,sum_const,sum_const,
    card_univ,Fintype.card_fin,nsmul_eq_mul,nsmul_eq_mul]
  have b : 32*(n:ℚ)^4 ≤ (trials n:ℚ)*weight u - ∑ j, (u (x j):ℚ) := by
    exact le_sub_iff_add_le.mpr (by rw [add_comm];exact le_of_not_ge nx)
  refine (le_of_eq ?_).trans (sub_le_sub (mul_le_mul_of_nonneg_left b ht.le) le_rfl)
  unfold t trials c
  push_cast
  exact tilt_eq np

end SSEID.Hill
end
