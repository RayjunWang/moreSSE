import Paper.ElimFibre

/-! # Uniform polynomial exponents for the lattice equations -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Elimination
open WilliamsSSE.Lattice Module Matrix
open WilliamsSSE.Linear (Height)
variable {V I : Type} [AddCommGroup V] [Module ℚ V] [Fintype I] {L : AddSubgroup V}
  {a : Gauge V} {F : I → Dual ℚ V} {n h m u d k j r H t w : ℕ}
  {b : Basis (Fin n) ℚ V} {X : Matrix I (Fin n) ℤ} {Y : Matrix (Fin n) I ℤ}
  {W : Submodule ℚ V}

def sizeBits (n r h t w : ℕ) := n+(r+((t+w)+h))
def costBits (n r m h d t : ℕ) := d+h+sizeBits n r h t (m+h)+1

theorem size_bound {h₀ t₀ w₀ : ℕ} (n r : ℕ) (u : Forms.Fits h h₀)
    (v : Forms.Fits t t₀) (y : Forms.Fits w w₀) :
    Forms.Fits (size n r h t w) (sizeBits n r h₀ t₀ w₀) :=
  (Forms.count n).mul ((Forms.count r).mul ((v.mul y).mul u))

theorem cost_bound {m₀ h₀ d₀ t₀ : ℕ} (n r : ℕ) (f : Forms.Fits m m₀)
    (u : Forms.Fits h h₀) (q : Forms.Fits d d₀) (v : Forms.Fits t t₀) :
    Forms.Fits (cost n r m h d t) (costBits n r m₀ h₀ d₀ t₀) :=
  (q.mul u).add (size_bound n r u v (f.mul u))

def smallBits (n r m h : ℕ) :=
  costBits n r m h ((r+(m+h))*r) (Pivot.inverseBits r (m+h))

def liftBits (n r m h w : ℕ) :=
  n+smallBits n r m h+sizeBits n r h (Pivot.inverseBits r (m+h)) w+1

omit [Fintype I] in
theorem matrix (p : SmallBasis L a (h:ℚ) b) (f : Equations L a m F)
    {m₀ h₀ : ℕ} (r : Forms.Fits m m₀) (s : Forms.Fits h h₀) :
    ∃ X : Matrix I (Fin n) ℤ,
      (∀ i j, F i (b j)=(X i j:ℚ)) ∧ Height X (2^(m₀+h₀)) := by
  choose x t using fun i j => f.integral i (b j) (p.belongs j)
  refine ⟨Matrix.of x,t,fun i j => ?_⟩
  have y : |(x i j:ℚ)| ≤ ((m*h:ℕ):ℚ) := by
    rw [← t,Nat.cast_mul]
    exact (f.bound _ _).trans (mul_le_mul_of_nonneg_left (p.small j) (by positivity))
  rw [← Int.cast_abs] at y
  exact (show |x i j| ≤ ((m*h:ℕ):ℤ) by exact_mod_cast y).trans
    (by exact_mod_cast (show m*h ≤ _ from r.mul s))

end WilliamsSSE.Paper.Elimination
end
