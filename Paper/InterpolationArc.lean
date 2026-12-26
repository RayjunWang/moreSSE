import Paper.InterpolationGauge

/-! # The fixed-determinant path with explicit constants -/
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

def direct (w : S) (p : Bridge.Board I) := schur w p.D p.entrance p.exit
def first (f r : ℝ) (p : Bridge.Board I) := leading f r p.entrance
def last (f r : ℝ) (p : Bridge.Board I) := leading f r p.exit

def bound (b θ : ℝ) := b * (b^2*θ + (b*topError b θ + b*topError b θ))

structure Arc (t : Bridge.Calibration k p q z₀ h) (A : ℝ → M) : Prop where
  regular : ∃ (U L : ℝ → M) (v : ℝ → W) (c : S),
    OnePole h t.r t.R A U L
      (straight (first t.f t.r p) (first t.f t.r q)) v c
  initial : A 0 = direct t.w p
  final : A 1 = direct t.w q
  low : ∀ s ∈ J, Vanish (2*k) (A s - start t.base)
  peak : ∀ s ∈ J, Peak t.r (t.b^3) (A s)
  small : ∀ s ∈ J, Peak t.r (bound t.b t.θ) (A s - start t.base)
  high : ∀ s ∈ J, High t.r (2*k) t.θ (A s)

theorem path (t : Bridge.Calibration k p q z₀ h)
    (m : (direct t.w p).det = (direct t.w q).det) : ∃ A, Arc t A := by
  obtain ⟨γ,y⟩ := inner_data t.positive t.lt t.ext t.pole t.source.graph t.simple
  obtain ⟨Z,z'⟩ := ready_range t.window t.low y
  obtain ⟨j⟩ := Fintype.card_pos_iff.mp ((show 0 < 3 by decide).trans_le t.count)
  have a := corrected (b := t.b) (h := h) (Z := Z) (c := γ)
    (u₁ := t.b^2*t.θ) (u₂ := t.θ) (z := t.b^3) j (t.source.as_data t.pole) (t.target.as_data t.pole)
  simp only [regularHub,regular_eq] at a
  obtain ⟨A,U,L,X,v,g,_,_,_,xe,ini,fin,d⟩ := a m z' t.window.margins
  subst X
  exact ⟨A,⟨U,L,v,γ,g⟩,ini,fin,fun s hs => (d s hs).1,fun s hs => (d s hs).2.1,
    fun s hs => (d s hs).2.2.1,fun s hs => (d s hs).2.2.2⟩

theorem exists_arc (t : Bridge.Calibration k p q z₀ h)
    (el : Rounding.Elementary k E) (er : Rounding.Elementary k F)
    (l : Lifted (Bridge.series z₀) p.D q.D p.entrance p.exit q.entrance q.exit
      E.val F.val x y) : ∃ A, Arc t A := by
  apply path
  have d := congrArg Matrix.det (l.intertwines t.pole.inv)
  rw [det_mul,det_mul,el.vertex.dt,er.vertex.dt,one_mul,mul_one] at d
  exact d

end WilliamsSSE.Paper.Interpolation
end
