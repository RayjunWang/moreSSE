import Paper.NormalBoard

/-! # Equality of the low coefficients and the diagonal inverse estimate -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Normalization
open Williams Williams.Rounding Williams.Crossing Williams.Rounding.Hub
open Estimate Duration PowerSeries
variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  {s : Scale} {r R f : ℝ} {w : Rounding.S}
  {n d m k l j p c N B T D : ℕ}
  {Z T₀ U : Scalar} {x : Sheet I}
  {H : Matrix I I Rounding.S} {a b : I → ℝ}


structure LowPart (s : Scale) (R : ℝ) (k : ℕ) (v : I → Rounding.S) : Prop where
  integral : ∀ i, IP (v i)
  positive : ∀ i n, 0 ≤ coeff n (v i)
  starts : ∀ i, coeff 0 (v i) = 0
  ends : ∀ i n, k ≤ n → coeff n (v i) = 0
  inverse : ∃ Z : Matrix I I Rounding.S,
    Bound R (s.val 0 200) Z ∧ (1 - Matrix.diagonal v) * Z = 1

omit [Fintype I] in
theorem diag_eq (v : I → Rounding.S) :
    Rounding.start v = 1 - Matrix.diagonal v := by
  ext i j
  simp only [Rounding.start,Matrix.sub_apply,Matrix.one_apply,Matrix.diagonal_apply]
  split <;> simp

theorem low {V : Duration.W I I} (hr : 0 ≤ R)
    (t : Base R j (Crossing.rho s.budget) (basic k V)) :
    LowPart s R k (basic k V) := by
  have e := diagonal_data hr ((by linarith [s.large] : 24 ≤ s.L).trans s.ample) t
  rw [diag_eq] at e
  refine ⟨basic_ip _ _,basic_pos _ _,t.empty,?_,e.2⟩
  intro i n h
  rw [basic,lift_coeff,at_early,if_neg (not_lt.mpr h)]
  simp

omit [Fintype I] in
theorem split_returns (v : Fit k d p c T₀ U x)
    (q : Standard l k x.D) (z : Duration.Valid Z) (inv : (1-lift Z () ())*w=1) :
    lift (x.returns Z) = Matrix.diagonal (basic k x.D) + highPart k x Z := by
  have e := split_schur v q z inv
  rw [Sheet.schur v z inv,diag_eq] at e
  rw [← sub_add_eq_sub_sub] at e
  exact sub_right_injective e

omit [Fintype I] [DecidableEq I] in
theorem common {x y : Sheet I} (e : early k x.D = early k y.D) :
    basic k x.D = basic k y.D := by
  funext i
  rw [basic,basic,e]

end WilliamsSSE.Paper.Normalization
end
