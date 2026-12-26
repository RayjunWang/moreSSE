import Paper.RealSign

/-! # A nonsingular system for the normalized left Perron row -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Orbit
open Matrix Finset _root_.WilliamsSSE.Paper.Oscillation
variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J]
  {P : Matrix I I ℝ} {w x y : I → ℝ} {r : ℝ} {m n q k : ℕ}

def system (P : Matrix I I ℝ) (r : ℝ) :=
  r • (1 : Matrix I I ℝ) - Pᵀ + of (fun _ _ => (1:ℝ))

theorem system_mul (P : Matrix I I ℝ) (r : ℝ) (y : I → ℝ) :
    system P r *ᵥ y = r • y - y ᵥ* P + fun _ => ∑ i, y i := by
  rw [system,add_mulVec,sub_mulVec,smul_mulVec,one_mulVec,mulVec_transpose]
  congr 1
  funext i
  simp [mulVec,dotProduct]

theorem system_weight (p : Weight P w r) : system P r *ᵥ w = fun _ => 1 := by
  rw [system_mul,p.mul,p.sum,sub_self,zero_add]

theorem system_zero [Nonempty I] (h : ∀ i, 0 < x i) (e : P *ᵥ x = r • x)
    (t : system P r *ᵥ y = 0) : ∑ i, y i = 0 := by
  have a := congrArg (fun u => u ⬝ᵥ x) t
  simp only [system_mul,add_dotProduct,sub_dotProduct,smul_dotProduct,← dotProduct_mulVec,
    e,dotProduct_smul,smul_eq_mul,sub_self,zero_add,zero_dotProduct] at a
  have b : 0 < ∑ i, x i := sum_pos (fun i _ => h i) univ_nonempty
  simp only [dotProduct,← mul_sum] at a
  exact (mul_eq_zero.mp a).resolve_right b.ne'

theorem system_kernel [Nonempty I] (p : Weight P w r) (h : ∀ i, 0 < x i)
    (e : P *ᵥ x = r • x) (s : ∀ i j, 0 < (P^q) i j) (t : system P r *ᵥ y = 0) : y = 0 := by
  have a := system_zero h e t
  have b : y ᵥ* P = r • y := by
    rw [system_mul,a,show (fun _ : I => (0:ℝ)) = 0 by rfl,add_zero,sub_eq_zero] at t
    exact t.symm
  obtain ⟨u,rfl⟩ := simple s p.pos (power_left p.mul q) (power_left b q)
  simp only [Pi.smul_apply,smul_eq_mul,← mul_sum,p.sum,mul_one] at a
  rw [a,zero_smul]

theorem system_unit [Nonempty I] (p : Weight P w r) (h : ∀ i, 0 < x i)
    (e : P *ᵥ x = r • x) (s : ∀ i j, 0 < (P^q) i j) : IsUnit (system P r) := by
  rw [← mulVec_injective_iff_isUnit]
  intro u v f
  exact sub_eq_zero.mp (system_kernel p h e s (by rw [mulVec_sub,f,sub_self]))

end WilliamsSSE.Paper.Orbit
end
