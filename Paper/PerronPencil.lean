import Paper.OrbitNormal

/-! # A comparison with the Perron root by one linear solve -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.PerronTest
open Matrix Finset _root_.WilliamsSSE.Paper.Oscillation Perron
open _root_.WilliamsSSE.Paper.Orbit
variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  {A : Matrix I I ℕ} {x y w : I → ℝ} {r : ℝ} {i : I}
  {a b h t q k m n d e : ℕ}

def pencil (A : Matrix I I ℕ) (t h : ℕ) : Matrix I I ℝ :=
  (t:ℝ) • (1 : Matrix I I ℝ) - (h:ℝ) • realM A

theorem pencil_mul (A : Matrix I I ℕ) (t h : ℕ) (v : I → ℝ) :
    pencil A t h *ᵥ v = (t:ℝ) • v - (h:ℝ) • (realM A *ᵥ v) := by
  rw [pencil,sub_mulVec,smul_mulVec,smul_mulVec,one_mulVec]

theorem reflect_order (p : Normal A r w x i) (e : h*r < t)
    (c : 0 ≤ pencil A t h *ᵥ y) : 0 ≤ y := by
  obtain ⟨j,_,g⟩ := exists_min_image univ (fun k => y k / x k) ⟨i,mem_univ i⟩
  let u := y j / x j
  have z : ∀ k, u * x k ≤ y k := fun k => (le_div_iff₀ (p.pos k)).mp (g k (mem_univ k))
  have a : (realM A *ᵥ (u • x)) j ≤ (realM A *ᵥ y) j := by
    apply sum_le_sum
    exact fun k _ => mul_le_mul_of_nonneg_left (z k) (by
      change 0 ≤ (A j k:ℝ)
      positivity)
  rw [mulVec_smul,p.eigen,Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul,
    mul_left_comm u,show u * x j = y j from div_mul_cancel₀ _ (p.pos j).ne'] at a
  have b := c j
  rw [pencil_mul,Pi.sub_apply,Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul,
    Pi.zero_apply] at b
  have f : 0 ≤ y j := by
    by_contra! bad
    have l := mul_lt_mul_of_neg_right e bad
    have v := mul_le_mul_of_nonneg_left a (Nat.cast_nonneg (α:=ℝ) h)
    rw [mul_assoc] at l
    linarith
  exact fun k => LE.le.trans (mul_nonneg (div_nonneg f (p.pos j).le) (p.pos k).le) (z k)

theorem invertible (p : Normal A r w x i) (e : h*r < t) : IsUnit (pencil A t h) := by
  apply mulVec_injective_iff_isUnit.mp
  intro u v b
  exact le_antisymm
    (sub_nonneg.mp (reflect_order p e (y:=v-u) (by rw [mulVec_sub,b,sub_self])))
    (sub_nonneg.mp (reflect_order p e (y:=u-v) (by rw [mulVec_sub,b,sub_self])))

theorem compare_of_solution (p : Normal A r w x i) (sol : pencil A t h *ᵥ y = fun _ => 1)
    (c : 0 ≤ y) : h*r < t := by
  have a := congrArg (fun v => w ⬝ᵥ v) sol
  simp only [pencil_mul,dotProduct_sub,dotProduct_smul,dotProduct_mulVec,p.weight.mul,
    smul_dotProduct,smul_eq_mul] at a
  have b : (w ⬝ᵥ fun _ => (1:ℝ)) = 1 := by simp [dotProduct,p.weight.sum]
  rw [b,← mul_assoc,← sub_mul] at a
  have g : 0 ≤ w ⬝ᵥ y := sum_nonneg fun j _ => mul_nonneg (p.weight.pos j).le (c j)
  by_contra! z
  have f := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr z) g
  rw [a] at f
  norm_num at f

end WilliamsSSE.Paper.PerronTest
end
