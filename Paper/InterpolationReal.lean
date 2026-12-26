import Paper.InterpolationInput

/-! # Real interpolation with prescribed integral endpoints -/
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


open Estimate
variable {σ : Scale}


/-- The two paths have continuous coefficients in the weighted norm.
Their determinants are one, both jets are fixed, and the polynomial degree
uses the maximum entry degree of the actual integer left multiplier. -/
structure Deformation (σ : Scale) (g : Result t g₀ g₁)
    (A : ℝ → M) (P Q : ℝ → G) : Prop where
  left : (P 1).val = Bridge.castM g.U
  right : (Q 1).val = Bridge.castM g.B
  path : Multipliers k (matrixDegree g.U) t.r A (column t) (P 1) (Q 1) P Q
  regular : Arc t A
  invariant : ∀ s ∈ J, (A s).det = (A 0).det
  volume : ∀ s ∈ J, (P s).val.det = 1 ∧ (Q s).val.det = 1
  truncation : ∀ s ∈ J, Vanish (2*k) (A s - A 0)
  coefficients : ∀ s ∈ J, ∀ i j n, 2*k ≤ n →
    σ.val 2 (-900) ≤ rtn t.r (A s) i j n ∧ rtn t.r (A s) i j n ≤ σ.val 2 503
  x_cont : Transport.CPath (column t)
  y_cont : Transport.CPath (tail t Q)
  x_pos : Transport.Bright (column t)
  y_pos : Transport.Bright (tail t Q)
  x_size : ∀ s ∈ J, ∀ i, σ.val 1 (-120) ≤ column t s i ∧ column t s i ≤ σ.val 1 20
  y_size : ∀ s ∈ J, ∀ j, σ.val 1 (-920) ≤ tail t Q s j ∧ tail t Q s j ≤ σ.val 1 623
  x_start : column t 0 = first t.f t.r p
  y_start : tail t Q 0 = last t.f t.r p
  x_end : column t 1 = first t.f t.r q
  y_end : tail t Q 1 = last t.f t.r q
  asymptotic : ∀ s ∈ J, ∀ i j,
    Tendsto (rtn t.r (A s) i j) atTop (𝓝 (column t s i * tail t Q s j))

/-- Proposition 8.1. The uniform estimates are independent of the size of
the polynomial lift. -/
theorem real_path (u : ScaleData σ t) (g : Result t g₀ g₁) :
    ∃ A P Q, Deformation σ g A P Q := by
  obtain ⟨_,_,A,P,Q,e,f,_,_,a,m⟩ := g.curves
  have c := a.regular
  obtain ⟨_,_,_,_,d⟩ := c
  have y {s : ℝ} (hs : s ∈ J) := tail_bounds u a m hs
  refine ⟨A,P,Q,?_,?_,?_,a,d.constant,?_,?_,
    fun _ hs => estimates u a hs,straight_cont _ _,continuity a m,bright t,
    fun _ hs j => (σ.pos _ _).trans_le (y hs j).1,fun _ hs => u.column_bounds hs,
    fun _ hs => y hs,straight_first _ _,tail_at_start t Q m.right.first,
    straight_last _ _,tail_at_end a m,fun _ hs => limit a m hs⟩
  · rw [m.left.last,e]
  · rw [m.right.last,f]
  · rw [m.left.last,m.right.last]; exact m
  · intro s hs
    obtain ⟨_,hp⟩ := m.left.point s hs
    obtain ⟨_,hq⟩ := m.right.point s hs
    exact ⟨hp.dt,hq.dt⟩
  intro s hs
  have z := (a.low s hs).sub (a.low 0 start_in)
  rwa [sub_sub_sub_cancel_right] at z

end WilliamsSSE.Paper.Interpolation
end
