import Paper.RootBound

/-!
# A spectral gap from entrywise convergence on the original space
-/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.PeriodEstimate
open Matrix Polynomial
variable {I : Type} [Fintype I] [DecidableEq I]
  {M T P : Matrix I I ℂ} {z : ℂ} {x y : I → ℂ} {k n : ℕ}

open Filter Topology
variable {r : ℝ}

theorem eigen_pow (e : M *ᵥ x = z • x) (k : ℕ) : M^k *ᵥ x = z^k • x := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ',← mulVec_mulVec,ih,mulVec_smul,e,smul_smul,pow_succ]

theorem limit_column (h : ∀ i j, Tendsto
    (fun k : ℕ => (r : ℂ)⁻¹^k * (M^k) i j) atTop (𝓝 (P i j))) (v : I → ℂ) (i : I) :
    Tendsto (fun k : ℕ => (r : ℂ)⁻¹^k * (M^k *ᵥ v) i) atTop (𝓝 ((P *ᵥ v) i)) := by
  simp only [mulVec,dotProduct,Finset.mul_sum,← mul_assoc]
  exact tendsto_finsetSum Finset.univ (fun j _ => (h i j).mul_const (v j))

theorem gap (hr : 0 < r) (h : ∀ i j, Tendsto
    (fun k : ℕ => (r : ℂ)⁻¹^k * (M^k) i j) atTop (𝓝 (P i j)))
    (a : M *ᵥ x = z • x) (e : P *ᵥ x = 0) (u : x ≠ 0) : ‖z‖ < r := by
  obtain ⟨i,hi,_⟩ := Orbit.top_index u
  have g := limit_column h x i
  rw [e,Pi.zero_apply] at g
  obtain ⟨k,hk⟩ := (g.norm.eventually (gt_mem_nhds (by simpa only [norm_zero] using hi))).exists
  change ‖(r : ℂ)⁻¹^k * (M^k *ᵥ x) i‖ < ‖x i‖ at hk
  rw [eigen_pow a,Pi.smul_apply,smul_eq_mul,← mul_assoc,← mul_pow,
    norm_mul,norm_pow,norm_mul,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hr] at hk
  by_contra! l
  have t : 1 ≤ r⁻¹ * ‖z‖ := by rw [inv_mul_eq_div,le_div_iff₀ hr,one_mul]; exact l
  exact hk.not_ge (le_mul_of_one_le_left hi.le (one_le_pow₀ t))

theorem residual_root (e : P * T = 0) (h : M = T + (r : ℂ) • P)
    (a : z ∈ T.charpoly.roots) (nz : z ≠ 0) :
    z ∈ M.charpoly.roots ∧ ∃ x : I → ℂ, x ≠ 0 ∧ M *ᵥ x = z • x ∧ P *ᵥ x = 0 := by
  obtain ⟨x,hx,p⟩ := (Orbit.root_iff (a:=z) (V:=T)).mp
    (by simpa only [Orbit.eigenlist,Multiset.mem_toList] using a)
  have g : P *ᵥ (T *ᵥ x) = 0 := by rw [mulVec_mulVec,e,zero_mulVec]
  rw [p,mulVec_smul] at g
  have q := (smul_eq_zero.mp g).resolve_left nz
  have b : M *ᵥ x = z • x := by rw [h,add_mulVec,p,smul_mulVec,q,smul_zero,add_zero]
  refine ⟨?_,x,hx,b,q⟩
  simpa only [Orbit.eigenlist,Multiset.mem_toList] using
    (Orbit.root_iff (a:=z) (V:=M)).mpr ⟨x,hx,b⟩

end WilliamsSSE.Paper.PeriodEstimate
end
