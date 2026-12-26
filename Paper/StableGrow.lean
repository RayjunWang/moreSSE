import Paper.StableMeasure

/-! # Short spanning vectors before taking the integral basis -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.StableOrder
open Module WilliamsSSE.Order WilliamsSSE.Filtered Williams.PositiveDelay
variable {J Z : Type} [Fintype J] [DecidableEq J] [PartialOrder Z]
  {A : Matrix J J ℤ} {l : J → Z} {n m q k : ℕ}
open WilliamsSSE.Lattice
open WilliamsSSE.Linear (Height)
variable {a : Gauge (Matrix J J ℚ)} {u d v r H : ℕ}
variable {t P : algebra A l} {Y : Matrix J J ℤ}
  {g : Gauge (algebra A l)} {o : Basis (Fin m) ℚ (algebra A l)}
  {x y : algebra A l} {X : Matrix J J ℤ} {b : ℕ}

theorem grow (p : Projection t P n) (h : Peak a entry)
    (s : ∀ x, g x=(d:ℚ)*a x.val) (z : Height A (2^u)) :
    short (adjoin (embed A l).range p).toAddSubgroup g
      ((d*2^orderBits (Fintype.card J) u:ℕ):ℚ) = ⊤ := by
  apply top_unique
  apply (built_small h z l).trans
  apply Submodule.span_le.mpr
  intro x j
  apply member (includes p _ j.1.1)
  rw [s,Nat.cast_mul]
  exact mul_le_mul_of_nonneg_left j.2 (Nat.cast_nonneg d)

theorem reads (s : ∀ x, g x=(d:ℚ)*a x.val) (u : up X=(d:ℚ) • x.val) :
    g x=a (up X) := by rw [s,u,a.scale,abs_of_nonneg (Nat.cast_nonneg d)]

theorem reads_twice (hd : 0<d) (s : ∀ x, g x=(d:ℚ)*a x.val)
    (u : up X=(d:ℚ) • x.val) (v : up Y=(d:ℚ) • y.val) :
    g (x*y) ≤ a (up (X*Y)) := by
  rw [map_mul,u,v,smul_mul_assoc,mul_smul_comm,a.scale,abs_of_nonneg (Nat.cast_nonneg d)]
  have c : (1:ℚ) ≤ d := by exact_mod_cast hd
  rw [show (d:ℚ) • (x.val*y.val)=(d:ℚ) • (x*y).val from rfl,
    a.scale,abs_of_nonneg (Nat.cast_nonneg d),← s]
  exact le_mul_of_one_le_left (g.nonneg _) c

end WilliamsSSE.Paper.StableOrder
end
