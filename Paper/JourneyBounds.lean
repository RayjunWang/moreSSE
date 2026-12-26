import Paper.JourneyPad

/-! # Entry bounds in the common frame -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Machine
open Polynomial
variable {X Y Z : Type} {n f g a b : X → ℕ}
variable {Γ : View X} {Δ : View Y} {Θ : View Z}
open Matrix Williams Williams.PositiveDelay
namespace Journey
variable {m n r k l b d i j : ℕ} {F G H : Board m}

theorem pad_small (p : r ≤ m) (q : k ≤ m) {R : Pivot.Z r k} (h : Pivot.Small b R) :
    Pivot.Small b (pad p q R) := by
  intro i j
  by_cases u : ∃ a, Fin.castLE p a=i
  · obtain ⟨a,rfl⟩ := u
    by_cases v : ∃ z, Fin.castLE q z=j
    · obtain ⟨z,rfl⟩ := v
      rw [pad_read]
      exact h _ _
    push Not at v
    simp [pad,Matrix.mul_apply,embed,v]
  push Not at u
  simp [pad,Matrix.mul_apply,embed,u]

theorem cast_code (p : Pivot.Small b F) : Address.matrix (Address.code (2^b) F) = F := by
  apply Address.matrix_code
  intro i j
  rw [← Int.natCast_natAbs]
  exact Int.ofNat_le.mpr (p _ _)

abbrev Point (m b : ℕ) := Address.Label m (2^b) × Address.Label m (2^b)
def keys (m b : ℕ) : Numbers (Point m b) :=
  (Numbers.fin (Address.labels m (2^b))).pair (Numbers.fin (Address.labels m (2^b)))

def first (x : Point m b) := Address.matrix x.1
def last (x : Point m b) := Address.matrix x.2
def source (x : Point m b) := first x * last x
def dest (x : Point m b) := last x * first x

theorem read_bound (x : Address.Label m (2^b)) : Pivot.Small b (Address.matrix x) := by
  intro i j
  apply Int.ofNat_le.mp
  rw [Int.natCast_natAbs]
  exact Address.small x _ _

theorem bounded (x : Point m b) : Pivot.Small (m+(b+b)) (dest x) :=
  (read_bound x.2).mul (read_bound x.1)

end Journey

end WilliamsSSE.Paper.Machine
end
