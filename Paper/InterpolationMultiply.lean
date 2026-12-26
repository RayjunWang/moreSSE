import Paper.InterpolationPolynomial

/-! # Both multipliers with the full jet and the explicit polynomial degree -/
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

variable {A A' : ℝ → Matrix I I Rounding.S} {X₀ Y₀ : ℝ → I → ℝ}
  {F₀ T₀ : ℝ → (Matrix I I Rounding.S)ˣ} {α : ℝ}

structure Multipliers (k d : ℕ) (r : ℝ) (A : ℝ → M) (x : ℝ → V)
    (P Q : G) (F T : ℝ → G) : Prop where
  left : WeightedPath r k F P
  right : WeightedPath r k T Q
  degree : ∃ L : ℝ → PM, Transport.Family (d+4*(2*k+1)) L ∧
    ∀ s ∈ J, (F s).val = castSeries (L s)
  flat : ∀ s ∈ J, Vanish (2*k) ((F s).val-1)
  flat' : ∀ s ∈ J, Vanish (2*k) ((T s).val-1)
  column : ∀ s ∈ J, Spec r (F s).val *ᵥ x 0 = x s
  action : ∀ s ∈ J, act (F s) (A 0) (T s)⁻¹ = A s

theorem multiply {x w : ℝ → V} {B : ℝ → M} (p : Crossing.Pair h r R A B x w)
    (n : 3 ≤ Fintype.card I) (hk : 0 < k)
    (ha : 0 < α) {U : PM} (un : U.det = 1) (flat : Transport.Jet (2*k) U)
    (deg : ∀ i j, (U i j).natDegree ≤ d)
    (cx : Transport.CPath x) (cw : Transport.CPath w)
    (px : Transport.Bright x) (pw : Transport.Bright w)
    (col : Transport.atR r U *ᵥ x 0 = x 1)
    (row : w 1 ᵥ* Transport.atR h U = α • w 0)
    (low : ∀ s ∈ J, Vanish (2*k) (A 0-A s))
    {P₁ Q : G} (left : P₁.val = castSeries U) (eqn : P₁.val * A 0 = A 1 * Q.val) :
    ∃ F T : ℝ → G, Multipliers k d r A x P₁ Q F T := by
  obtain ⟨L,v⟩ := Transport.two_point n (by omega : 0 < 2*k) p.hpos p.order ha un flat
    deg x w cx cw px pw col row
  let D := fun s => castSeries (L s)
  have hr := (p.hpos.trans p.order).le
  have hR := hr.trans p.large.le
  have z : D 0 = 1 := by simp [D,v.begin_at]
  have l : P₁.val = D 1 := by simp [D,v.end_at,left]
  obtain ⟨F,c,fc⟩ := poly_weighted hr v.regular v.begin_at l (fun s _ => v.flat s) v.det
  have m : Walk R (rightOf A B D) := by
    apply p.across (poly_walk hR v.regular)
    · intro s hs
      rw [spec_cast]
      exact v.col s hs
    intro s hs
    rw [spec_cast]
    exact ⟨_,v.row s hs⟩
  have a : rightOf A B D 0 = 1 := by rw [rightOf,z,mul_one,p.ba 0 start_in]
  have b : Q.val = rightOf A B D 1 := p.end_right (by rw [← l,eqn])
  obtain ⟨T,q,tv⟩ := weighted hr (m.restrict hr p.large.le) a b
    (fun s hs => p.right_near hs (poly_flat (v.flat s)) (low s hs))
    (fun s hs => p.right_det hs (by rw [show D s = castSeries (L s) from rfl,
      cast_det,v.det s hs,Polynomial.coe_one]))
  refine ⟨F,T,c,q,⟨L,v.regular,fc⟩,?_,?_,?_,fun s hs => p.right_relation hs (fc s hs) (tv s hs)⟩
  · intro s hs
    rw [fc s hs]
    exact poly_flat (v.flat _)
  · intro s hs
    have y := (((poly_flat (v.flat s)).right (A 0)).add (low s hs)).left (B s)
    rw [Matrix.sub_mul,one_mul,sub_add_sub_cancel,Matrix.mul_sub,p.ba s hs,
      ← Matrix.mul_assoc] at y
    rw [tv s hs]
    exact y
  intro s hs
  rw [fc s hs,spec_cast]
  exact v.col s hs

end WilliamsSSE.Paper.Interpolation
end
