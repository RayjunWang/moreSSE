import Paper.InterpolationEndpoint

/-! # Constructing the two multipliers for this polynomial pair -/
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

theorem Result.curves (g : Result t g₀ g₁) :
    ∃ (E F : G) (A : ℝ → M) (P Q : ℝ → G),
      E.val = Bridge.castM g.U ∧ F.val = Bridge.castM g.B ∧
      Rounding.Elementary k E ∧ Rounding.Elementary k F ∧ Arc t A ∧
      Multipliers k (matrixDegree g.U) t.r A (Interpolation.column t) E F P Q := by
  obtain ⟨E,el,e⟩ := Bridge.elementary g.left
  obtain ⟨F,er,f⟩ := Bridge.elementary g.right
  have eqn := g.schur
  have jet := Bridge.flat g.firstJet
  have col := g.column
  rw [← e] at eqn jet col
  rw [← f] at eqn
  have m := congrArg Matrix.det eqn
  rw [det_mul,det_mul,el.vertex.dt,er.vertex.dt,one_mul,mul_one] at m
  obtain ⟨A,a⟩ := path t m
  obtain ⟨w,pair,cx,cw,pw,wi,wf⟩ := a.selections
  obtain ⟨α,ha,row⟩ := g.sign _ _ wi wf
  obtain ⟨C,_,lift,un,flat,_⟩ := obtain_poly el jet
  have deg := degree (e.symm.trans lift) (le_degree g.U)
  rw [← e,lift,spec_cast] at row
  rw [lift,spec_cast] at col
  rw [← a.initial,← a.final] at eqn
  have low (s : ℝ) (hs : s ∈ J) : Vanish (2*k) (A 0 - A s) := by
    have b := (a.low 0 start_in).sub (a.low s hs)
    rwa [sub_sub_sub_cancel_right] at b
  have atR : Transport.atR t.r C *ᵥ Interpolation.column t 0 = Interpolation.column t 1 := by
    rw [Interpolation.column,straight_first,straight_last]
    exact col
  obtain ⟨P,Q,h⟩ := multiply pair t.count t.window.hk ha un flat deg cx cw
    (bright t) pw atR row low lift eqn
  exact ⟨E,F,A,P,Q,e,f,el,er,a,h⟩

end WilliamsSSE.Paper.Interpolation
end
