import Paper.ConeFunctional

/-!
# The sign of a nonzero leading coefficient governs the integer columns
-/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Stationary
open Williams Williams.Components Williams.PositiveDelay Matrix Filter Topology
open WilliamsSSE.Signed (Mat)
open WilliamsSSE.Perron (realM realM_pow Both other)
variable {m n : ℕ} {A : Mat m m} {B : Mat n n} {r s : ℝ}
  {x y : Fin m → ℝ} {u v : Fin n → ℝ}

namespace PerronPair

theorem column_limit (h : PerronPair A r x y) (a : Column m) (i : Fin m) :
    Tendsto (fun k : ℕ => r⁻¹^k * toReal (ints (A^k) *ᵥ a) i)
      atTop (𝓝 (x i * dot y a)) := by
  have p := tendsto_finsetSum Finset.univ fun j _ => (h.limit i j).mul_const (toReal a j)
  change Tendsto _ _ (𝓝 (x i * (y ⬝ᵥ toReal a)))
  simp only [cast_product,← realM_pow,Matrix.mulVec,dotProduct,Finset.mul_sum,← mul_assoc]
  exact p

theorem eventually_positive (h : PerronPair A r x y) (a : Column m)
    (e : 0 < dot y a) :
    ∀ᶠ k : ℕ in atTop, ∀ i, 0 < (ints (A^k) *ᵥ a) i := by
  apply eventually_all.mpr
  intro i
  filter_upwards [(h.column_limit a i).eventually (lt_mem_nhds (mul_pos (h.pos i) e))]
    with k hk
  have t : 0 < toReal (ints (A^k) *ᵥ a) i :=
    pos_of_mul_pos_right hk (pow_nonneg (inv_nonneg.mpr h.rate.le) _)
  exact Int.cast_pos.mp t

theorem positive_dot (h : PerronPair A r x y) {a : Column m}
    (p : ∀ i, 0 ≤ a i) (e : a ≠ 0) : 0 < dot y a := by
  obtain ⟨j,hj⟩ : ∃ j, a j ≠ 0 := by
    contrapose! e
    exact funext e
  change 0 < ∑ i, y i * toReal a i
  apply Finset.sum_pos'
  · exact fun i _ => mul_nonneg (h.weight i).le (Int.cast_nonneg (p i))
  exact ⟨j,Finset.mem_univ _,mul_pos (h.weight j)
    (Int.cast_pos.mpr (lt_of_le_of_ne (p j) hj.symm))⟩

theorem cone_iff (h : PerronPair A r x y) (z : D A) :
    cone A z ↔ z = 0 ∨ 0 < h.functional z := by
  constructor
  · rintro ⟨i,a,p,rfl⟩
    by_cases e : a = 0
    · left
      rw [e,map_zero]
    right
    rw [h.eval_level]
    exact mul_pos (pow_pos (inv_pos.mpr h.rate) _) (h.positive_dot p e)
  rintro (rfl|g)
  · exact ⟨0,0,fun _ => le_rfl,map_zero _⟩
  obtain ⟨i,a,rfl⟩ := represent z
  rw [h.eval_level] at g
  have e : 0 < dot y a := pos_of_mul_pos_right g (pow_nonneg (inv_nonneg.mpr h.rate.le) _)
  obtain ⟨k,q⟩ := (h.eventually_positive a e).exists
  exact ⟨i+k,ints (A^k) *ᵥ a,fun j => (q j).le,raise_by i k a⟩

end PerronPair

end WilliamsSSE.Paper.Stationary
end
