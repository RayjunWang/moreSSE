import Paper.BoundsInputs

/-! # An explicit common period and polynomial exponent for a recurrent pair -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.ShortLag
open Matrix Williams Williams.PositiveDelay Williams.Components
variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
  [LinearOrder I] [LinearOrder J] [LinearOrder K]
  {A : Matrix I I ℕ} {B : Matrix J J ℕ} {C : Matrix K K ℕ}
  {U : Matrix I J ℕ} {V : Matrix J I ℕ} {X : Matrix J K ℕ} {Y : Matrix K J ℕ}
  {k q m n b t : ℕ} {p : Prop}

def periodBits (n : ℕ) := (n+1)*(n+1)+(n+1)

theorem period_size (n : ℕ) : Forms.Fits (Linear.period n) (periodBits n) := by
  have h : Forms.Fits (n+1).factorial ((n+1)*(n+1)) :=
    (Nat.factorial_le_pow _).trans ((Forms.count (n+1)).pow _)
  exact h.mul (Forms.count _)

def liveBits (n b : ℕ) :=
  StableOrder.rawBits (n+n) n n ((n+n)*(n+n)) ((n+n)*(n+n)) ((n+n)*(n+n)) b (periodBits n)

theorem uniform {s s₀ n₀ j d c : ℕ}
    (a : j ≤ n) (v : d ≤ n) (g : c ≤ n)
    (l : s ≤ (j+d)*(j+d)) (h : n₀ ≤ s₀) (i : s₀ ≤ s)
    (u : Forms.Fits k (StableOrder.rawBits (j+d) j c s s₀ n₀ b (periodBits n))) :
    Forms.Fits k (liveBits n b) := by
  have m : s ≤ (n+n)*(n+n) := l.trans (by gcongr)
  have m₁ := i.trans m
  have m₂ := h.trans m₁
  apply Nat.le_trans u
  unfold liveBits
  gcongr
  exact one_le_two

theorem saturation (t : Fintype.card I ≤ n) (r : Recurrent A) :
    Saturated (ints A ^ Linear.period n) :=
  ((recurrent_int _).mpr r).saturate (good_ints _) (t.trans (Nat.le_succ _))

end WilliamsSSE.Paper.ShortLag
end
