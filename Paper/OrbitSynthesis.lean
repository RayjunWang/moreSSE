import Paper.OrbitLevel

/-! # Induction to a uniform first nonnegative iterate -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Orbit
open Matrix Finset Perron
variable {I : Type} [Fintype I] [DecidableEq I] {A : Matrix I I ℕ} {i j k : I}
  {m n p q d a b r t N : ℕ}
variable {y : I → ℤ}
open _root_.WilliamsSSE.Paper.Oscillation
open WilliamsSSE.Paper.Forms (Fits)

def base (d a b : ℕ) := 2*(1+d*stage d a b)

theorem base_ge (d a b : ℕ) : 2 ≤ base d a b := by unfold base;omega

theorem base_pow (d a b n : ℕ) : 0 < (base d a b)^n :=
  pow_pos (lt_of_lt_of_le (by decide : 0 < 2) (base_ge ..)) _

theorem budget_return (u : 0 < p) (v : p ≤ d) (w : 0 < N)
    (h : base d a b * N ≤ n) : stage d a b * (N+1) ≤ n/p := by
  apply (Nat.le_div_iff_mul_le u).mpr
  apply le_trans _ h
  have g : N+1 ≤ 2*N := by omega
  have e := Nat.mul_le_mul (Nat.mul_le_mul_left (stage d a b) g) v
  refine e.trans ?_
  unfold base
  nlinarith only [w]

theorem Input.raise (h : Input A y a b) (s : Screen A y) (x : Below A y i N)
    (w : 0 < N) (t : base (Fintype.card I) a b * N ≤ n) : 0 ≤ iterateColumn A y n i := by
  by_cases q : ∃ p, Return A i p
  · obtain ⟨p,g⟩ := q
    have u := Nat.mod_lt n g.1
    have f := h.level x g u (s _ _ g _ u) (budget_return g.1 g.2.1 w t)
    rwa [Nat.div_add_mod] at f
  have z := Nat.mul_le_mul_right N (base_ge (Fintype.card I) a b)
  exact x.transient q (by omega)

theorem Input.rate (h : Input A y a b) (s : Screen A y) (r : ℕ) :
    ∀ i, depth A i ≤ r → ∀ n ≥ (base (Fintype.card I) a b)^r, 0 ≤ iterateColumn A y n i := by
  induction r with
  | zero =>
    intro i t
    exact ((depth_positive A i).not_ge t).elim
  | succ r ih =>
    intro i t n h'
    rw [pow_succ'] at h'
    exact h.raise s (fun j g => ih j (by omega)) (base_pow ..) h'

def stop (d a b : ℕ) := base d a b ^ d

theorem Input.full (h : Input A y a b) (s : Screen A y) :
    ∀ n ≥ stop (Fintype.card I) a b, 0 ≤ iterateColumn A y n :=
  fun n w i => h.rate s _ i (depth_le _ _) n w

end WilliamsSSE.Paper.Orbit
end
