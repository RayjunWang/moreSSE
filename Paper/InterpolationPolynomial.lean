import Paper.InterpolationBlocks

/-! # The polynomial lift satisfies both evaluation conditions -/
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

theorem of_solves (t : Bridge.Calibration k p q z₀ h)
    (d₀ : Bridge.Model (p.matrix z₀) g₀) (d₁ : Bridge.Model (q.matrix z₀) g₁)
    (v : Marks.Solves k (p.matrix z₀) (q.matrix z₀) g₀ g₁)
    (w : Bridge.Weights D₀ h) (a : ∀ i, 0 < w.row g₀ i) (b : ∀ i, 0 < w.row g₁ i) :
    Nonempty (Result t g₀ g₁) := by
  obtain ⟨U,B,x,y,wu,wb,fu,fb,rel,act⟩ := v
  change Bridge.left U x * p.matrix z₀ = q.matrix z₀ * Bridge.right B y at rel
  change Marks.cols g₁ (Bridge.left U x) = g₀ at act
  rw [← two_mul] at fu fb
  have l := Bridge.lift rel
  have eq := l.intertwines t.pole.inv
  have pc := l.column t.pole t.source.graph t.target.graph
  obtain ⟨E,el,he⟩ := Bridge.elementary wu
  obtain ⟨F,er,hf⟩ := Bridge.elementary wb
  rw [← he,← hf] at l
  obtain ⟨A,c⟩ := exists_arc t el er l
  have left := c.peak 0 start_in
  have right := c.peak 1 end_in
  rw [c.initial] at left
  rw [c.final] at right
  have s : PositiveRow h (direct t.w p) (w.row g₀) :=
    ⟨a,(kernel t left _).mp (w.killed d₀.exactness)⟩
  have z : PositiveRow h (direct t.w q) (w.row g₁) :=
    ⟨b,(kernel t right _).mp (w.killed d₁.exactness)⟩
  exact ⟨U,B,x,y,wu,wb,fu,fb,rel,act,(blocks rel).1,(blocks rel).2,eq,pc,⟨_,_,s,z⟩,
    fun _ _ => c.orient _ s z (w.along act)⟩

/-- Proposition 7.2. The comparison and positivity hypotheses are expressed in
one common module, so that the equality of columns records the specified map. -/
theorem polynomial [Module.IsTorsionFree ℤ D₀] {a : ℕ} (rank : Module.rank ℤ D₀ ≤ a)
    (size : 2*a+1 ≤ Fintype.card I) (four : 4 ≤ Fintype.card I)
    (t : Bridge.Calibration k p q z₀ h) (u : p.Primitive z₀) (v : q.Primitive z₀)
    (x : Bridge.Model (p.matrix z₀) g₀) (y : Bridge.Model (q.matrix z₀) g₁)
    (det : (p.matrix z₀).det = (q.matrix z₀).det)
    (init : ((1-z₀)*(q.matrix z₀).det).coeff 0 = 1)
    (e : Bridge.Matched k (p.matrix z₀) (q.matrix z₀) g₀ g₁)
    (w : Bridge.Weights D₀ h) (l : ∀ i, 0 < w.row g₀ i) (r : ∀ i, 0 < w.row g₁ i) :
    Nonempty (Result t g₀ g₁) :=
  of_solves t x y (Bridge.corrected rank size four t u v x y det init e) w l r

end WilliamsSSE.Paper.Interpolation
end
