import Paper.ShortMotionPivot

/-!
# Incoming edge lifts with a specified range of singleton fibers
-/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.ShortEdges
open Williams Williams.Components WilliamsSSE.Bridge WilliamsSSE.Signed WilliamsSSE.Paper
open Matrix Polynomial Periods Decoration
open scoped Fin.CommRing Fin.NatCast
variable {m n l d : ℕ} {A : Mat m m} {B : Mat n n} {g : Fin m → Fin n}
variable {t : ℕ} {C : Mat l l} {r : Fin l → ℕ}

/-- A positive depth can only be entered from the preceding depth. -/
def Ordered (C : Mat l l) (r : Fin l → ℕ) : Prop :=
  ∀ x y, 0 < C x y → 0 < r y → r x + 1 = r y

/-- The base sites up to depth t already have a single copy. Every incoming
edge lifts uniquely once its target copy is fixed. -/
structure Cover (A : Mat m m) (C : Mat l l) (r : Fin l → ℕ) (t : ℕ) where
  loc : Fin m → Fin l
  key : Fin m → Fin m → ℕ → ℕ
  numbered : Rows loc Always A (C.submatrix id loc) key
  first : ∀ x, r x ≤ t → ∃! i, loc i = x
  eq : ∀ i j, r (loc i) ≤ t → A i j = C (loc i) (loc j)
  unchanged : ∀ i j a, r (loc i) ≤ t → key i j a = a

/-- Coordinates for collapsing one more layer. -/
structure Layer (f : Fin m → Fin l) (r : Fin l → ℕ) (t n : ℕ) where
  g : Fin m → Fin n
  p : Fin n → Fin l
  through : ∀ i, p (g i) = f i
  first : ∀ x, r x ≤ t+1 → ∃! j, p j = x
  same : ∀ j, r (p j) ≠ t+1 → ∃! i, g i = j

theorem Cover.zero (a : Cover A C r t) (o : Ordered C r)
    (i : Fin m) (y : Fin l) (s : t < r (a.loc i)) (h : r y = t+1) :
    C (a.loc i) y = 0 := by
  by_contra! e
  have := o _ _ (Nat.pos_of_ne_zero e) (by omega)
  omega

end WilliamsSSE.Paper.ShortEdges
end
