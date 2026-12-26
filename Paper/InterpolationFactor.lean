import Paper.InterpolationResidue

/-! # Transport of the pole row through the right multiplier -/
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


def tail (t : Bridge.Calibration k p q z₀ h) (Q : ℝ → G) (s : ℝ) :=
  last t.f t.r p ᵥ* Spec t.r ((Q s)⁻¹).val

theorem Arc.clear_walk (a : Arc t A) : Crossing.Walk t.R (clear t.r A) := by
  obtain ⟨_,_,_,_,g⟩ := a.regular
  exact g.as_pair.fwd

theorem factor (a : Arc t A) (m : Multipliers k d t.r A (column t) P₁ Q₁ P Q)
    (hs : s ∈ J) :
    Spec t.r (clear t.r A s) = -vecMulVec (column t s) (tail t Q s) := by
  have hr := t.pole.hr.le
  obtain ⟨_,f⟩ := m.left.point s hs
  obtain ⟨_,g⟩ := m.right.point s hs
  have u := zero_eval hr f.fwd
  have v := zero_eval hr g.back
  have w := (a.clear_walk.restrict hr t.pole.hrR).at start_in
  have e : clear t.r A s = (P s).val * clear t.r A 0 * ((Q s)⁻¹).val := by
    rw [clear,clear,← m.action s hs,act,Matrix.mul_smul,Matrix.smul_mul]
  rw [e,spec_mul hr le_rfl (inside_mul hr u w) v,spec_mul hr le_rfl u w,
    clear,a.initial,initial_eval,Matrix.mul_neg,Matrix.neg_mul,mul_vecMulVec,vecMulVec_mul]
  have c := m.column s hs
  rw [column,straight_first] at c
  rw [c]
  rfl

theorem tail_at_start (t : Bridge.Calibration k p q z₀ h) (Q : ℝ → G) (v : Q 0 = 1) :
    tail t Q 0 = last t.f t.r p := by
  rw [tail,v,inv_one,Units.val_one,spec_ident,vecMul_one]

theorem tail_at_end (a : Arc t A) (m : Multipliers k d t.r A (column t) P₁ Q₁ P Q) :
    tail t Q 1 = last t.f t.r q := by
  have e := factor a m end_in
  rw [clear,a.final,final_eval,column,straight_last,neg_inj] at e
  obtain ⟨i⟩ := Fintype.card_pos_iff.mp ((show 0 < 3 by decide).trans_le t.count)
  funext j
  exact mul_left_cancel₀ (t.target.column.pos i).ne'
    (congrArg (fun X => X i j) e.symm)

end WilliamsSSE.Paper.Interpolation
end
