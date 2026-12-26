import Paper.PerronRemainder

/-!
# A positive pair of Perron eigenvectors including the singleton case
-/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Stationary
open Williams Williams.Components Williams.PositiveDelay Matrix Filter Topology
open WilliamsSSE.Signed (Mat)
open WilliamsSSE.Perron (realM realM_pow Both other)
variable {m n : ℕ} {A : Mat m m} {B : Mat n n} {r s : ℝ}
  {x y : Fin m → ℝ} {u v : Fin n → ℝ}

structure PerronPair (A : Mat m m) (r : ℝ) (x y : Fin m → ℝ) : Prop where
  rate : 0 < r
  pos : ∀ i, 0 < x i
  weight : ∀ i, 0 < y i
  right : realM A *ᵥ x = r • x
  left : y ᵥ* realM A = r • y
  mass : y ⬝ᵥ x = 1
  limit : ∀ i j, Tendsto (fun k : ℕ => r⁻¹^k * (realM A ^ k) i j)
    atTop (𝓝 (x i * y j))

theorem singleton_pair : PerronPair (1 : Mat 1 1) 1 (fun _ => 1) (fun _ => 1) := by
  have e : realM (1 : Mat 1 1) = 1 := by
    ext i j
    simp [realM,Matrix.one_apply]
  refine ⟨zero_lt_one,fun _ => zero_lt_one,fun _ => zero_lt_one,?_,?_,?_,?_⟩
  · rw [e,one_mulVec,one_smul]
  · rw [e,vecMul_one,one_smul]
  · simp [dotProduct]
  intro i j
  simp only [e,one_pow,inv_one,one_mul,Matrix.one_apply,Subsingleton.elim i j,if_true]
  exact tendsto_const_nhds

theorem positive_pair (a : PrimitiveGraph A) : ∃ r x y, PerronPair A r x y := by
  rcases Growth.bounded a le_rfl with ⟨h,q⟩|z
  · subst m
    rw [q]
    exact ⟨_,_,_,singleton_pair⟩
  have f : Marker.Full A := ⟨_,Growth.horizon_pos _,z⟩
  let : Nonempty (Fin m) := a.1
  obtain ⟨r,x,y,b⟩ := Perron.both f
  exact ⟨r,x,y,lt_trans zero_lt_one b.right.larger,b.right.pos,b.left.pos,
    b.right.eq,b.left_mul,b.normalized,normalized b f⟩

end WilliamsSSE.Paper.Stationary
end
