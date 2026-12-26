import Paper.SeriesRows

/-! # Equivalence with the finite matrix bounds used in Sections 6 to 9 -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Series
open Williams Williams.Rounding Williams.Crossing Filter
open scoped Topology

variable {r b : ℝ} {f : Rounding.S}

variable {h : 0 < r} {I : Type} [Fintype I]

theorem norm_limit (h : 0 < r) (x : disk h) :
    Tendsto (fun m => Rounding.norm r m (x:Rounding.S)) atTop (𝓝 ‖x‖) := by
  have w : Tendsto (fun m : ℕ => m+1) atTop atTop :=
    tendsto_atTop_mono (fun m => Nat.le_succ m) tendsto_id
  exact (sum_coord h x).tendsto_sum_nat.comp w

def forget (A : Matrix I I (disk h)) : Matrix I I Rounding.S := A.map Subtype.val

theorem row_limit (A : Matrix I I (disk h)) (i : I) :
    Tendsto (fun m => Rounding.row r m (forget A) i) atTop (𝓝 (∑ j, ‖A i j‖)) :=
  tendsto_finsetSum Finset.univ fun j _ => norm_limit h (A i j)

theorem bound_iff (A : Matrix I I (disk h)) :
    Bound r b (forget A) ↔ rowNorm A ≤ b := by
  rw [rowNorm_le]
  constructor
  · intro u
    exact ⟨u.nonneg,fun i => le_of_tendsto (row_limit A i)
      (Eventually.of_forall fun m => u.rows m i)⟩
  rintro ⟨a,u⟩
  refine ⟨a,fun m i => le_trans ?_ (u i)⟩
  exact Finset.sum_le_sum fun j _ => coord_size h (A i j) m

theorem matrix_iff (h : 0 < r) (A : Matrix I I Rounding.S) :
    Bound r b A ↔ ∃ B : Matrix I I (disk h), forget B = A ∧ rowNorm B ≤ b := by
  constructor
  · intro u
    let f (i j : I) : disk h := ⟨A i j,show Inside r (A i j) from ⟨b,u.size h.le i j⟩⟩
    let B := Matrix.of f
    have w : forget B = A := by exact Matrix.ext fun _ _ => rfl
    exact ⟨B,w,(bound_iff B).mp (by rwa [w])⟩
  rintro ⟨B,rfl,y⟩
  exact (bound_iff B).mpr y

theorem smaller (h : 0 < r) {R : ℝ} (hr : r ≤ R)
    {A : Matrix I I Rounding.S} (u : Bound R b A) :
    ∃ B : Matrix I I (disk h), forget B = A ∧ rowNorm B ≤ b := by
  apply (matrix_iff h _).mp
  refine ⟨u.nonneg,fun m i => le_trans ?_ (u.rows m i)⟩
  apply Finset.sum_le_sum
  intro j _
  exact Finset.sum_le_sum fun k _ =>
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h.le hr k) (abs_nonneg _)

end WilliamsSSE.Paper.Series
end
