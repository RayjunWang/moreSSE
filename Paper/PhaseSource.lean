import Paper.PhaseEventual

/-! # Detecting the sign of a source loop before taking the quotient -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.PhaseColor
open WilliamsSSE.Order Corner
variable {E F P : Type} [Ring E] [Ring F] {Λ : Subring E} {Ω : Subring F}
  {e f x y z : E} {π : E →+* F} {h : ℕ} {μ : E → ℝ}
open Matrix Finset Williams.PositiveDelay WilliamsSSE.Filtered
open _root_.WilliamsSSE.Paper.Oscillation Perron
variable {J : Type} [Fintype J] [DecidableEq J] {k q n : ℕ}
  {B : Matrix J J ℕ} {U V : Matrix J J ℝ} {w a : J → ℝ} {r : ℝ} {j : J}
variable [PartialOrder P] [DecidableEq P] {l : J → P}
  {X Y : Matrix J J ℚ} {C Z : Matrix J J ℤ}
variable {χ : E → Matrix J J ℚ}

structure Source (C : Matrix J J ℤ) (l : J → P) (e : E) (χ : E → Matrix J J ℚ)
    (k : ℕ) : Prop where
  onto : Function.Surjective l
  fills : Filled l l C
  unit : up C^k*χ e=up C^k
  support : ∀ x, Supported l (χ x)
  comm : ∀ x, up C*χ x=χ x*up C
  sub : ∀ x y, χ (x-y)=χ x-χ y
  mul : ∀ {x y}, Arrow e e x → Arrow e e y → χ (x*y)=χ x*χ y

theorem Source.character (s : Source C l e χ k) (p : P) {w : fibre l p → ℝ}
    (t : Line (face l p (up C)) w) :
    Character e (fun x => multiplier w (face l p (χ x))) := by
  constructor
  · apply t.unit (k:=k)
    rw [← face_pow p s.fills.supp,← face_mul p (supports_pow s.fills.supp k) (s.support e),s.unit]
  · intro x y _ _
    rw [s.sub,face_sub,minus]
  · intro x y u v
    rw [s.mul u v,face_mul p (s.support x) (s.support y)]
    exact t.product (face_commute p s.fills.supp (s.support _) (s.comm _))
      (face_commute p s.fills.supp (s.support _) (s.comm _))

variable [Fintype P] [Algebra ℚ E] {K : Type} [Fintype K] [DecidableEq K]
  {A : Matrix K K ℕ} {ψ : E →ₗ[ℚ] Matrix K K ℚ}

theorem Source.detects (s : Source C l e χ k)
    (h : ∀ x, Arrow e e x → ∀ n, Rounding.Good (up C) n (χ x) → Eventually A ψ x) :
    ∃ m : P → E → ℝ, Detects A ψ e m := by
  choose w t using diagonal_lines s.fills s.onto
  refine ⟨fun p x => multiplier (w p) (face l p (χ x)),fun p => s.character p (t p),?_⟩
  intro x u b
  obtain ⟨n,v⟩ := eventual s.fills s.onto t (s.support x) (s.comm x) b
  exact h x u n v

end WilliamsSSE.Paper.PhaseColor
end
