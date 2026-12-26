import Paper.PhaseLine
import Paper.IntegerSign

/-! # Diagonal blocks of rational filtered matrices -/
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

def Supported (l : J → P) (X : Matrix J J ℚ) :=
  ∀ i j, ¬ l i ≤ l j → X i j=0

omit [DecidableEq P] in
theorem supported (h : Allowed l l C) : Supported l (up C) :=
  fun i j k => by rw [up_apply,h i j k,Int.cast_zero]

abbrev fibre (l : J → P) (p : P) := {i // l i=p}

def diagonal (l : J → P) (p : P) (X : Matrix J J ℚ) :
    Matrix (fibre l p) (fibre l p) ℚ := Matrix.of fun i j => X i.val j.val

omit [DecidableEq J] in
theorem diag_mul (p : P) (a : Supported l X) (b : Supported l Y) :
    diagonal l p (X*Y)=diagonal l p X*diagonal l p Y := by
  apply Matrix.ext
  intro x y
  change (X*Y) x.val y.val = _
  rw [Matrix.mul_apply,Matrix.mul_apply]
  let L := univ.filter fun z => l z=p
  have e : ∀ z, z ∈ L ↔ l z=p := by simp [L]
  let f := fun z => X x.val z * Y z y.val
  calc
    _ = ∑ z ∈ L, f z := by
      symm
      apply Finset.sum_subset (Finset.subset_univ L)
      intro z _ hz
      by_cases h : l x.val ≤ l z
      · have g : ¬ l z ≤ l y.val := by
          intro g
          rw [x.property] at h
          rw [y.property] at g
          exact hz ((e z).mpr (le_antisymm g h))
        simp [f,b z y.val g]
      · simp [f,a x.val z h]
    _ = _ := Finset.sum_subtype L e f

def realLift (J : Type) [Fintype J] [DecidableEq J] :
    Matrix J J ℚ →+* Matrix J J ℝ := (Rat.castHom ℝ).mapMatrix

def face (l : J → P) (p : P) (X : Matrix J J ℚ) := realLift _ (diagonal l p X)

theorem face_mul (p : P) (a : Supported l X) (b : Supported l Y) :
    face l p (X*Y)=face l p X*face l p Y := by
  unfold face
  rw [diag_mul p a b,map_mul]

omit [PartialOrder P] in
theorem face_sub (l : J → P) (p : P) (X Y : Matrix J J ℚ) :
    face l p (X-Y)=face l p X-face l p Y := by
  unfold face
  rw [← map_sub];rfl

end WilliamsSSE.Paper.PhaseColor
end
