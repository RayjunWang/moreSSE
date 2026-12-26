import Paper.RadicalStep

/-! # Coordinates in a basis adapted to a descending filtration -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Radical
open Module
variable {R : Type} [Ring R] [Algebra ℚ R] {J : Ideal R}
  {x y : R} {c : Dual ℚ R} {a b : ℚ} {u : Rˣ} {n h : ℕ}
variable {A : Fin n → R} {f : Fin n → Dual ℚ R} {i j : Fin n}
  {U G : Type} [Group U] [Group G] [Finite G]

structure Chart (J : Ideal R) (A : Fin n → R) (f : Fin n → Dual ℚ R) : Prop where
  inJ : ∀ i, A i ∈ J
  expand : ∀ x ∈ J, ∑ i, f i x • A i = x
  delta : ∀ i j, f j (A i) = if j=i then 1 else 0

structure Triangular (J : Ideal R) (A : Fin n → R) (f : Fin n → Dual ℚ R) : Prop
    extends Chart J A f where
  strict : ∀ i j, j ≤ i → ∀ x ∈ J, f j (A i*x) = 0

theorem adapted (p : Chart J A f) (d : Fin n → ℕ) (W : ℕ → Set R)
    (m : Monotone d) (q : ∀ i, A i ∈ W (d i))
    (v : ∀ k y, y ∈ W k → ∀ x ∈ J, y*x ∈ W (k+1))
    (z : ∀ k y, y ∈ W k → ∀ i, d i < k → f i y = 0) :
    Triangular J A f :=
  ⟨p,fun i j e x h => z _ _ (v _ _ (q i) x h) j (Nat.lt_succ_of_le (m e))⟩

theorem Triangular.direction (t : Triangular J A f) (e : j ≤ i) (l : (u:R)=1+A i) (k : ℤ) :
    Shift J (f j) ((u^k:Rˣ):R) (k*(if j=i then 1 else 0)) := by
  have y : Shift J (f j) (u:R) (f j (A i)) := by
    rw [l]
    exact step (t.inJ i) (t.strict i j e)
  rw [← t.delta]
  exact y.zpow k

omit [Finite G] in
theorem subgroup (φ : U →* G) (u : U) (k : ℤ) (b : ℕ) (h : φ u^b=1) :
    φ (u ^ ((b:ℤ)*k)) = 1 := by
  rw [map_zpow,zpow_mul,zpow_natCast,h,one_zpow]

def correction (b : ℕ) (a : ℚ) : ℤ := (b:ℤ)*(-⌊a/b⌋)

theorem reduce (m : 0 < n) (a : ℚ) :
    0 ≤ a+(correction n a:ℚ) ∧ a+(correction n a:ℚ) < n := by
  have p : 0 < (n:ℚ) := by exact_mod_cast m
  have l := (le_div_iff₀ p).mp (Int.floor_le (a/n))
  have r := (div_lt_iff₀ p).mp (Int.lt_floor_add_one (a/n))
  unfold correction
  push_cast
  constructor <;> linarith

end WilliamsSSE.Paper.Radical
end
