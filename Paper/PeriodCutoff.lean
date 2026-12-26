import Paper.PeriodInteger

/-!
# Certifying both one and two distinct least-period orbits
-/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.PeriodEstimate
open Matrix Polynomial
variable {I : Type} [Fintype I] [DecidableEq I]
  {M T P : Matrix I I ℂ} {z : ℂ} {x y : I → ℂ} {k n : ℕ}

open Filter Topology
variable {r : ℝ}

open Stationary Perron Signed Periods Streams Growth
variable {m d : ℕ} {A : Mat m m} {v w : Fin m → ℝ}

open Finset Williams.Components
variable {a a₀ p N : ℕ}

theorem one_or_more [Nonempty (Fin m)] (h : Double A p) (hp : 0 < p)
    (ha : 0 < a₀) (u : (a₀+1)*p ≤ 2^a₀) (d : ℕ) [NeZero d] (hd : 2*p*a₀ ≤ d) :
    0 < orbitCount A d := by
  let a := d/(2*p)
  have p₂ : 0 < 2*p := by omega
  have g : a₀ ≤ a := (Nat.le_div_iff_mul_le p₂).mpr (by rwa [mul_comm])
  have e := lt_of_lt_of_le ha g
  have t : d/2 < 2^a := by
    have l : d < 2*((a+1)*p) := by
      rw [← mul_assoc,mul_right_comm]
      exact Nat.lt_mul_div_succ d p₂
    have y := growth_from u g
    omega
  have b : 0 < trace (A^d) := lt_of_lt_of_le (by positivity : 0 < 2^a)
    (mass_lower h hp rfl e)
  have c := lt_of_le_of_lt (excess_integer h hp (NeZero.pos d) rfl e)
    (Nat.mul_lt_mul_of_pos_right t b)
  have l := Nat.lt_of_mul_lt_mul_left c
  rw [orbit_identity] at l
  by_contra! f
  rw [Nat.eq_zero_of_le_zero f,mul_zero,zero_add] at l
  exact (lt_irrefl _ l).elim

def twiceCut (p : ℕ) := Primitive.rounds (4*p) * (2*p)

theorem two_exp (hp : 0 < p) (hd : twiceCut p ≤ d) :
    0 < d/(2*p) ∧ 4*d ≤ 2^(d/(2*p)) := by
  have p₂ : 0 < 2*p := by omega
  have u := (Nat.le_div_iff_mul_le p₂).mpr hd
  refine ⟨(Primitive.rounds_pos _).trans_le u,?_⟩
  refine le_trans ?_ (Primitive.large (4*p) _ u)
  have e := Nat.lt_mul_div_succ d p₂
  calc
    _ ≤ 4 * (2*p*(d/(2*p)+1)) := Nat.mul_le_mul_left 4 e.le
    _ = _ := by ring

theorem two_or_more [Nonempty (Fin m)] (h : Double A p) (hp : 0 < p)
    (d : ℕ) [NeZero d] (hd : twiceCut p ≤ d) : 2 ≤ orbitCount A d := by
  obtain ⟨ha,b⟩ := two_exp hp hd
  have t := le_trans b (mass_lower h hp rfl ha)
  have e := le_trans (Nat.mul_le_mul_right (excess A d) b)
    (excess_integer h hp (NeZero.pos d) rfl ha)
  have l : 2 * excess A d ≤ trace (A^d) := by
    apply Nat.le_of_mul_le_mul_left _ (NeZero.pos d)
    calc
      _ = (2*d) * excess A d := by ring
      _ ≤ (4*d) * excess A d := Nat.mul_le_mul_right _ (by omega)
      _ ≤ _ := e.trans (Nat.mul_le_mul_right _ (by omega))
  rw [orbit_identity] at t l
  apply Nat.le_of_mul_le_mul_left _ (NeZero.pos d)
  omega

theorem two_tail (h : PrimitiveGraph A) (q : ¬(m = 1 ∧ A = 1)) (d : ℕ)
    [NeZero d] (g : twiceCut (m*m+m*m) ≤ d) : 2 ≤ orbitCount A d := by
  let _ := h.1
  have z : 0 < m := by simpa using Fintype.card_pos (α:=Fin m)
  exact two_or_more (Primitive.twice h q) (by positivity) d g

end WilliamsSSE.Paper.PeriodEstimate
end
