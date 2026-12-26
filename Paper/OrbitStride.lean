import Paper.OrbitFactors

/-! # A spacing-independent estimate when all roots have modulus at least one -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Orbit
open Finset
variable {l r : List ℂ} {a b : ℂ} {x y : Seq} {i j k n m d N R : ℕ}
  {A B C D K α : ℝ}

def Large (l : List ℂ) := ∀ a ∈ l, 1 ≤ ‖a‖
def sample (x : Seq) (i m j : ℕ) := ‖x (i+(j+1)*m)‖
def block (x : Seq) (i m d : ℕ) := ∑ j ∈ range d, sample x i m j

theorem block_pos (x : Seq) (i m d : ℕ) : 0 ≤ block x i m d :=
  sum_nonneg fun _ _ => norm_nonneg _

theorem scale (p : 1 ≤ ‖a‖) (m : ℕ) (b : ℂ) : ‖(a^m)⁻¹ * b‖ ≤ ‖b‖ := by
  rw [norm_mul,norm_inv,norm_pow]
  exact mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀ (one_le_pow₀ p))

theorem gap_le (p : 1 ≤ ‖a‖) (x : Seq) (i m : ℕ) :
    ‖gap a m x i‖ ≤ ‖x i‖ + ‖x (i+m)‖ :=
  (norm_sub_le ..).trans (add_le_add le_rfl (scale p _ _))

theorem restore (p : 1 ≤ ‖a‖) (x : Seq) (i m : ℕ) :
    ‖x i‖ ≤ ‖gap a m x i‖ + ‖x (i+m)‖ := by
  calc
    _ = ‖gap a m x i + (a^m)⁻¹ * x (i+m)‖ := by rw [gap,sub_add_cancel]
    _ ≤ _ := (norm_add_le ..).trans (add_le_add le_rfl (scale p _ _))

theorem first_le (x : Seq) (i m d : ℕ) : ‖x (i+m)‖ ≤ block x i m (d+1) := by
  rw [block,sum_range_succ']
  have h := sum_nonneg (s:=range d) (fun j _ => show 0 ≤ sample x i m (j+1) from norm_nonneg _)
  simpa only [sample,Nat.zero_add,one_mul] using le_add_of_nonneg_left h
    (a:=sample x i m 0)

theorem gap_sum (p : 1 ≤ ‖a‖) (x : Seq) (i m d : ℕ) :
    block (gap a m x) i m d ≤ 2*block x i m (d+1) := by
  have w (j : ℕ) : sample (gap a m x) i m j ≤ sample x i m j + sample x i m (j+1) := by
    unfold sample
    rw [Nat.succ_mul (j+1),← add_assoc]
    exact gap_le p x _ _
  unfold block
  apply le_trans (sum_le_sum (fun j _ => w j))
  rw [sum_add_distrib,two_mul]
  apply add_le_add
  · rw [sum_range_succ]
    exact le_add_of_nonneg_right (norm_nonneg _)
  rw [sum_range_succ']
  exact le_add_of_nonneg_right (norm_nonneg _)

theorem unsteady (p : Kills l y) (h : Large l) (i m : ℕ) :
    ‖y i‖ ≤ ((2:ℝ)^l.length-1)*block y i m l.length := by
  induction l generalizing y with
  | nil =>
    have e : y i = 0 := p i
    simp [e]
  | cons a l ih =>
    have b := h a List.mem_cons_self
    have nz : a ≠ 0 := by
      intro e
      norm_num [e] at b
    have t := ih (p.residual nz m) (fun x w => h x (List.mem_cons_of_mem _ w))
    have s : (0:ℝ) ≤ 2^l.length-1 := sub_nonneg.mpr (one_le_pow₀ (by norm_num))
    have z := t.trans (mul_le_mul_of_nonneg_left (gap_sum b y i m l.length) s)
    rw [List.length_cons,pow_succ]
    linarith only [z,restore b y i m,first_le y i m l.length]

end WilliamsSSE.Paper.Orbit
end
