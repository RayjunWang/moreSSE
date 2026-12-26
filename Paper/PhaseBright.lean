import Paper.PhaseDiagonal

/-! # Returning to a phase gives a strictly positive integer matrix -/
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

omit [PartialOrder P] in
theorem face_up (l : J → P) (p : P) (C : Matrix J J ℤ) :
    face l p (up C)=Oscillation.cast (Williams.PositiveDelay.part l l p C) := by
  ext i j
  change ((↑(C i.val j.val):ℚ):ℝ)=(C i.val j.val:ℝ)
  simp

theorem face_pow (p : P) (c : Allowed l l C) (k : ℕ) :
    face l p (up C^k)=face l p (up C)^k := by
  unfold face
  rw [← map_pow]
  change realLift _ (up (Williams.PositiveDelay.part l l p (C^k)))=
    (realLift _ (up (Williams.PositiveDelay.part l l p C)))^k
  rw [part_pow p c,map_pow,map_pow]

omit [DecidableEq P] in
theorem supports_pow (c : Allowed l l C) (k : ℕ) : Supported l (up C^k) := by
  rw [← map_pow]
  exact supported (c.pow _)

theorem face_commute (p : P) (c : Allowed l l C) (u : Supported l X)
    (w : up C*X=X*up C) :
    face l p (up C)*face l p X=face l p X*face l p (up C) := by
  rw [← face_mul p (supported c) u,w,face_mul p u (supported c)]

theorem diagonal_lines (c : Filled l l C) (o : Function.Surjective l) (p : P) :
    ∃ w, Line (face l p (up C)) w := by
  have ne : Nonempty (fibre l p) := part_nonempty o _
  have h := c.part_bright p
  rw [face_up,← ints_nat h.good,cast_ints]
  apply line
  intro i j
  let Z := Williams.PositiveDelay.part l l p C
  change 0 < (Z i j).toNat
  have t : 0 < Z i j := h i j
  omega

end WilliamsSSE.Paper.PhaseColor
end
