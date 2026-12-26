import Paper.ListsQuotient

/-! # A bound on the interpolated high part alone -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Interpolation
open Williams Williams.Rounding Williams.Crossing Matrix PowerSeries Filter
open scoped Topology
variable {I : Type} [Fintype I] [DecidableEq I]
  {k d n : ℕ} {r a b h R e u u₁ u₂ z τ s : ℝ}
local notation "M" => Matrix I I Rounding.S
local notation "G" => (Matrix I I Rounding.S)ˣ
local notation "PM" => Matrix I I (Polynomial ℝ)
local notation "J" => Set.Icc (0 : ℝ) 1
local notation "V" => I → ℝ
local notation "W" => I → Rounding.S
local notation "dim" => (Fintype.card I : ℝ)
variable {H₀ H₁ H D Z : Matrix I I Rounding.S} {v₀ v₁ v l : I → Rounding.S} {x₀ x₁ : I → ℝ} {c : Rounding.S}


/-- The third estimate controls the terms after subtraction of the
common diagonal. Its bound contains no standalone low-part norm. -/
theorem interpolate_strict (j : I)
    (p : Balanced r R e u k D H₀ v₀) (q : Balanced r R e u k D H₁ v₁)
    (m : (raw H₀ v₀).det = (raw H₁ v₁).det)
    (z : RangeData h r R e b k D Z c (raw H₀ v₀).det) :
    ∃ (Y U L : ℝ → M) (y : ℝ → I → S), OnePole h r R Y U L (fun _ => 1) y c ∧
      Y 0 = raw H₀ v₀ ∧ Y 1 = raw H₁ v₁ ∧ ∀ s ∈ J,
        Vanish k (Y s-D) ∧ Peak r (erosion (Fintype.card I) e b+(e+b+e)) (Y s) ∧
        Peak r (erosion (Fintype.card I) e b + (e+e)) (Y s-D) ∧
        High r k (u-erosion (Fintype.card I) e b) (Y s) := by
  let U := fun s => blend s H₀ H₁
  let w := fun s => blend s v₀ v₁
  let L := reverseOf U
  let d := (raw H₀ v₀).det
  let Y := fun s => adjust d j (U s) (L s) (w s)
  let y := fun s => form d j (U s) (L s) (w s)
  have hr := (z.hh.trans z.order).le
  have hrR := z.large.le
  have hR := hr.trans hrR
  have walk : Walk R U :=
    blend_walk hR (add_base hR z.bd p.near) (add_base hR z.bd q.near)
  have lo (s : ℝ) (_ : s ∈ J) : Vanish k (U s-D) := blend_jet s p.short q.short
  have v (s : ℝ) (hs : s ∈ J) : Bound R e (U s-D) :=
    blend_off hR hs p.near q.near
  obtain ⟨rev,f,g,t⟩ := uniform_inverse hR z.hk z.dz z.inv z.tiny walk lo v
  have first : Y 0 = raw H₀ v₀ := by
    dsimp only [Y,U,w]
    rw [blend_zero,blend_zero,adjusted (z := d) rfl]
  have last : Y 1 = raw H₁ v₁ := by
    dsimp only [Y,U,w]
    rw [blend_one,blend_one,adjusted m.symm]
  refine ⟨Y,U,L,y,?_,first,last,?_⟩
  · refine ⟨z.hh,z.order,z.large,walk,rev,f,g,?_,fun _ => continuousOn_const,?_,?_,
      z.live,z.reciprocal,?_⟩
    · intro s hs
      rw [lift_ones]
      exact fixed_prod (f s hs) _
    · have b := form_arc hR walk rev (blend_col hR p.regular q.regular) f j
      rw [show U 0 = H₀ from blend_zero _ _,blend_zero] at b
      exact b
    · intro s hs
      rw [first]
      exact fixed_det (f s hs) _ _ _
    · rw [first]
      exact z.relation
  intro s hs
  have h₀ : L 0 * H₀ = 1 := by
    rw [← show U 0 = H₀ from blend_zero _ _]
    exact g 0 start_in
  have h₁ : L 1 * H₁ = 1 := by
    rw [← show U 1 = H₁ from blend_one _ _]
    exact g 1 end_in
  have a : CoeffBound r (4*(dim*perturbation (Fintype.card I) e b)^2)
      (fixCost d (U s) (L s) (w s)) :=
    exact_cost hr z.cost hs m (f s hs) h₀ h₁
      (p.displaced hr hrR (t s hs) (v s hs) (f s hs))
      (q.displaced hr hrR (t s hs) (v s hs) (f s hs))
      (p.polar hr hrR (t 0 start_in)) (q.polar hr hrR (t 1 end_in))
  have diff : Peak r (erosion (Fintype.card I) e b) (Y s - raw (U s) (w s)) :=
    adjust_peak hr (restrict_bound hr hrR (add_base hR z.bd (v s hs))) a j
  have eq : raw (U s) (w s) = blend s (raw H₀ v₀) (raw H₁ v₁) := blend_raw s _ _ _ _
  have low : Vanish k (raw (U s) (w s)-D) := by rw [eq]; exact blend_jet s p.low q.low
  refine ⟨adjust_low j _ low p.low,?_,?_,?_⟩
  rw [eq] at diff
  exact (blend_peak hs (p.peak hr hrR z.bd) (q.peak hr hrR z.bd)).restore diff
  · have small : Peak r e (vecMulVec (1:W) (w s)) := by
      rw [show w s = blend s v₀ v₁ from rfl,← blend_outer]
      exact blend_peak hs p.small q.small
    have q₀ : Peak r (e+e) (raw (U s) (w s) - D) := by
      rw [raw,sub_right_comm,sub_eq_add_neg _ (vecMulVec _ _)]
      exact ((restrict_bound hr hrR (v s hs)).peak hr).add (neg_peak small)
    apply q₀.restore
    rwa [sub_sub_sub_cancel_right]
  rw [eq] at diff
  exact (blend_high hs p.high q.high).change diff

end WilliamsSSE.Paper.Interpolation
end
