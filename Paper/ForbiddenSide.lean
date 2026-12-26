import Paper.ForbiddenGood

/-! # A common description of the two return sections -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Forbidden
open Williams Williams.Rounding Williams.Crossing
variable {k m n j : ℕ} {a h y : ℝ}
open Polynomial
local notation "S" => Rounding.S
local notation "P" => Polynomial ℝ
variable {p q u : Polynomial ℝ} {f g : Rounding.S}
open Matrix
local notation "I" => Fin 3
local notation "M" => Matrix I I S
local notation "PM" => Matrix I I P
local notation "G" => (Matrix I I S)ˣ
local notation "W" => I → S
local notation "V" => I → ℝ
local notation "N" => (2*k)

/-- U acts on the left. The sum of row i is uᵢ + (1−2X)vᵢ.
The quantity cᵢⱼ counts the monomials charged to the (i,j) entry. -/
structure Side (k : ℕ) where
  U : PM
  u : V
  v : I → P
  c : Matrix I I ℝ
  split : ∀ i, ∑ j, U i j = C (u i) + d * v i
  lo : ∀ i, 1/2 ≤ u i
  hi : ∀ i, u i ≤ 2
  enter : ∀ i, Whole (C (β * u i) * z^(3*(2*k)))
  integer : ∀ i j, Whole (U i j)
  low : ∀ i j, Deep (2*k) (((U-1) i j):S)
  high : ∀ i j, Ends (4*(2*k)) ((U-1) i j)
  stop : ∀ i, Ends (2*(2*k)) (v i)
  budget : ∀ i, ∑ j, c i j ≤ 3
  charge : ∀ i j, Fits ((U-1) i j) (c i j * (3*r^(2*k)))
  cost : ∀ i, Fits (v i) (18*b*r^(2*k))

namespace Side
variable (s : Side k)

def x (i : I) : ℝ := β*s.u i
def amp (i : I) : ℝ := δ*s.u i
def A (i : I) : P := C (s.x i) * z^(3*(2*k))
def B (k : ℕ) : P := C β * z^(2*k)
def E (i j : I) : P := -((s.U-1) i j) + C δ * (z^(2*k) * s.v i)
def run (i : I) (l : ℕ) : P := C (s.amp i) * (z^(2*k) * geom 2 l)
def Q (i j : I) : P := s.E i j + s.run i (3*(2*k))
def D : M := 1 - castSeries (Matrix.of s.Q)
def L : W := fun i => (s.A i:S)
def O (k : ℕ) : W := fun _ => (B k:S)
def T : PM := Matrix.of fun i j => -s.E i j
def correction (i : I) : P := C β * z^(3*(2*k)) * s.v i

theorem amplitude (i : I) : s.x i * β = s.amp i := by
  unfold x amp
  rw [← square]
  ring

theorem bounds (i : I) : δ/2 ≤ s.amp i ∧ s.amp i ≤ 2*δ := by
  unfold amp
  constructor
  · simpa only [mul_one_div] using mul_le_mul_of_nonneg_left (s.lo i) dp.le
  · rw [mul_comm 2]
    exact mul_le_mul_of_nonneg_left (s.hi i) dp.le

theorem xpos (i : I) : 0 < s.x i :=
  mul_pos btp (lt_of_lt_of_le (by norm_num) (s.lo i))

theorem D_at (i j : I) : s.D i j = (1:M) i j - (s.Q i j:S) := rfl

end Side

end WilliamsSSE.Paper.Forbidden
end
