import Paper.InterpolationInside

/-! # The entire positive null line, including arbitrary rescalings -/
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

variable {A : ℝ → Matrix I I Rounding.S}

def PositiveRow (h : ℝ) (B : M) (v : V) : Prop :=
  (∀ i, 0 < v i) ∧ v ᵥ* Spec h B = 0

theorem Arc.line (d : Arc t A) (hs : s ∈ J)
    {v w : V} (a : PositiveRow h (A s) v) (b : PositiveRow h (A s) w) :
    ∃ α : ℝ, 0 < α ∧ v = α • w := by
  obtain ⟨_,_,u,_,g⟩ := d.regular
  have f (x : V) (e : PositiveRow h (A s) x) :
      ∃ c : ℝ, x = c • nullRow h t.r u s := by
    apply g.as_pair.line s hs
    rw [clear,inner_clear t.positive t.lt (d.peak s hs),vecMul_smul,e.2,smul_zero]
  obtain ⟨c,hc⟩ := f v a
  obtain ⟨b',hb⟩ := f w b
  obtain ⟨i⟩ := Fintype.card_pos_iff.mp ((show 0 < 3 by decide).trans_le t.count)
  have nz : b' ≠ 0 := by
    intro e
    rw [e,zero_smul] at hb
    exact (b.1 i).ne' (congrFun hb i)
  have y : v = (c/b') • w := by rw [hb,smul_smul,div_mul_cancel₀ _ nz,hc]
  refine ⟨_,?_,y⟩
  exact pos_of_mul_pos_left ((a.1 i).trans_eq (congrFun y i)) (b.1 i).le

theorem Arc.orient (d : Arc t A) (U : M) {v₀ v₁ : V}
    (f : PositiveRow h (direct t.w p) v₀) (g : PositiveRow h (direct t.w q) v₁)
    (act : v₁ ᵥ* Spec h U = v₀)
    {a b : V} (u : PositiveRow h (direct t.w p) a) (v : PositiveRow h (direct t.w q) b) :
    ∃ α : ℝ, 0 < α ∧ b ᵥ* Spec h U = α • a := by
  rw [← d.initial] at f u
  rw [← d.final] at g v
  obtain ⟨x,xp,rfl⟩ := d.line start_in f u
  obtain ⟨y,yp,rfl⟩ := d.line end_in v g
  exact ⟨y*x,mul_pos yp xp,by rw [smul_vecMul,act,smul_smul]⟩

end WilliamsSSE.Paper.Interpolation
end
