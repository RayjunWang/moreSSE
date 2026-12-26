import Paper.OrbitExtent

/-! # Residue classes of the iteration on the original integer vector -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Orbit
open Matrix Finset _root_.WilliamsSSE.Paper.Oscillation Perron Williams.PositiveDelay
variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  {P : Matrix J J ℕ} {A : Matrix I I ℕ} {w x : J → ℝ} {r : ℝ} {m n q k N : ℕ}
  {ι : J → I} {y : I → ℤ} {j : J} {z : ℂ}
variable {a b t : ℕ}

def shifted (A : Matrix I I ℕ) (y : I → ℤ) (t : ℕ) := ints (A^t) *ᵥ y

theorem shifted_real (A : Matrix I I ℕ) (y : I → ℤ) (t : ℕ) (i : I) :
    (shifted A y t i:ℝ) = iterateColumn A y t i := by
  rw [iterateColumn,realM_pow]
  simp only [shifted,mulVec,dotProduct,Int.cast_sum,Int.cast_mul,
    ints,realM,map_apply,Nat.coe_castRingHom,Int.cast_natCast]

theorem shifted_size (h : t ≤ n) (g : ∀ i j, A i j ≤ 2^a)
    (u : ∀ i, (y i).natAbs ≤ 2^b) (i : I) :
    (shifted A y t i).natAbs ≤ 2^rangeCost (Fintype.card I) a b n := by
  have e := wide_col h g u i
  rw [← shifted_real] at e
  have s : |shifted A y t i| ≤ (2:ℤ)^rangeCost (Fintype.card I) a b n := by exact_mod_cast e
  exact Int.ofNat_le.mp (by simpa using s)

theorem residue (A : Matrix I I ℕ) (y : I → ℤ) (q t n : ℕ) :
    iterateColumn (A^q) (shifted A y t) n = iterateColumn A y (q*n+t) := by
  have z : (fun i => (shifted A y t i:ℝ)) = iterateColumn A y t := funext (shifted_real A y t)
  rw [iterateColumn,z,iterateColumn,iterateColumn,mulVec_mulVec,← realM_pow,← pow_mul,pow_add]

end WilliamsSSE.Paper.Orbit
end
