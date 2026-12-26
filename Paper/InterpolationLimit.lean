import Paper.InterpolationFactor

/-! # Continuity and the high coefficient limit -/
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


variable {p q : Bridge.Board I} {z₀ : Bridge.Z}
  {t : Bridge.Calibration k p q z₀ h}
  {E F : (Matrix I I Rounding.S)ˣ} {x y : I → Rounding.S}

open Williams.Restriction.Truncation
variable {D₀ : Type} [AddCommGroup D₀] [Module Bridge.Z D₀]
  {g₀ g₁ : Bridge.Slots I → D₀}
  {U B : Matrix I I Bridge.Z} {a₀ : Matrix I Unit Bridge.Z}
  {b₀ : Matrix Unit I Bridge.Z}

variable {A A' : ℝ → Matrix I I Rounding.S} {X₀ Y₀ : ℝ → I → ℝ}
  {F₀ T₀ : ℝ → (Matrix I I Rounding.S)ˣ} {α : ℝ}
variable {P Q : ℝ → (Matrix I I Rounding.S)ˣ}
  {P₁ Q₁ : (Matrix I I Rounding.S)ˣ}


omit [Fintype I] in
theorem wt_neg (A : M) (r : ℝ) {n : ℕ} (hn : 0 < n) (i j : I) :
    rtn r A i j n = -wt r A i j n := by
  have v : coeff n ((1:M) i j) = 0 := by
    rw [Matrix.one_apply]
    split <;> simp [coeff_one,hn.ne']
  rw [rtn,wt,wt,Matrix.sub_apply,map_sub,v,zero_sub,neg_mul]

theorem limit (a : Arc t A) (m : Multipliers k d t.r A (column t) P₁ Q₁ P Q)
    (hs : s ∈ J) (i j : I) :
    Tendsto (rtn t.r (A s) i j) atTop (𝓝 (column t s i * tail t Q s j)) := by
  have e : Inside t.R (divisor t.r * A s i j) := a.clear_walk.at hs i j
  have g := asym_pole t.pole.hr t.pole.hrR e
  change Tendsto (wt t.r (A s) i j) atTop (𝓝 (Spec t.r (clear t.r A s) i j)) at g
  rw [factor a m hs,Matrix.neg_apply,vecMulVec_apply] at g
  have h := g.neg
  rw [neg_neg] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  exact (wt_neg _ _ hn i j).symm

theorem continuity (a : Arc t A) (m : Multipliers k d t.r A (column t) P₁ Q₁ P Q) :
    Transport.CPath (tail t Q) := by
  intro j
  obtain ⟨i⟩ := Fintype.card_pos_iff.mp ((show 0 < 3 by decide).trans_le t.count)
  have y := (a.clear_walk i j).ev_cont t.pole.hr.le t.pole.hrR
  have x : ContinuousOn (fun s => column t s i) J := straight_cont _ _ i
  refine (y.neg.div x (fun s hs => (bright t s hs i).ne')).congr ?_
  intro s hs
  change tail t Q s j = -(Spec t.r (clear t.r A s) i j) / column t s i
  rw [factor a m hs,Matrix.neg_apply,vecMulVec_apply,neg_neg,
    mul_div_cancel_left₀ _ (bright t s hs i).ne']

end WilliamsSSE.Paper.Interpolation
end
