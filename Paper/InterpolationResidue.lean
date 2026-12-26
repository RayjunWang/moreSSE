import Paper.InterpolationJoined

/-! # The residue of the Schur complement in real coordinates -/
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

omit [Fintype I] in
theorem at_pole {z w : S} {f : ℝ} (g : HubPole r R f z w)
    {D : M} {l m : W} (q : Rounding.Hub.Valid (hub z D l m)) :
    Spec r (divisor r • schur w D l m) =
      -vecMulVec (leading f r l) (leading f r m) := by
  apply Matrix.ext
  intro i j
  have a := g.hr.le
  have b := a.trans g.hrR
  have e := poly_inside b (at_marks q i j)
  have x := poly_inside b (at_entrance q i)
  have y := poly_inside b (at_exit q j)
  have d := divisor_inside b r
  rw [spec_apply,schur,smul_sub,smul_smul,Matrix.sub_apply,Matrix.smul_apply,Matrix.smul_apply,
    smul_eq_mul,smul_eq_mul,vecMulVec_apply,ev_sub a g.hrR (d.mul b e) (g.regular.mul b (x.mul b y)),
    ev_mul a g.hrR d e,divisor_eval,inv_mul_cancel₀ g.hr.ne',sub_self,zero_mul,
    ev_mul a g.hrR g.regular (x.mul b y),ev_mul a g.hrR x y,g.lead]
  simp only [Matrix.neg_apply,vecMulVec_apply,leading,look,Pi.smul_apply,smul_eq_mul]
  ring

omit [DecidableEq I] in
theorem zero_eval (hr : 0 ≤ r) (v : Bound r b H) (i j : I) : Inside r (H i j) :=
  ⟨b,v.size hr i j⟩

theorem initial_eval (t : Bridge.Calibration k p q z₀ h) :
    Spec t.r (divisor t.r • direct t.w p) =
      -vecMulVec (first t.f t.r p) (last t.f t.r p) := at_pole t.pole t.source.graph

theorem final_eval (t : Bridge.Calibration k p q z₀ h) :
    Spec t.r (divisor t.r • direct t.w q) =
      -vecMulVec (first t.f t.r q) (last t.f t.r q) := at_pole t.pole t.target.graph

end WilliamsSSE.Paper.Interpolation
end
