import Paper.DeleteFactors

/-! # Linear growth of the bit bound under any order of elimination -/
set_option autoImplicit false
namespace WilliamsSSE.Paper.Prescription
open Matrix Williams Williams.PositiveDelay WilliamsSSE.Linear
open Williams.Components hiding Allowed Recurrent Phases
variable {I J K : Type} [Fintype I] [Fintype J] [LinearOrder I] [LinearOrder J]
    {A : Matrix I I ℕ} {B : Matrix J J ℕ} {U : Matrix I J ℕ} {V : Matrix J I ℕ}
    {g : I → ℕ} {h : J → ℕ} {l k p m n : ℕ} {X : Matrix I J ℤ} {Y : Matrix J I ℤ}
variable {a b c d r s : ℕ} {t : I}

def Growth (A : Matrix I I ℕ) (a b : ℕ) := ∀ p i j, (A^p) i j ≤ 2^(b+a*p)

theorem Growth.initial (u : ∀ i j, A i j ≤ 2^b) (h : Fintype.card I+b ≤ a) :
    Growth A a 0 := by
  intro p i j
  rw [zero_add]
  exact (Orbit.power_size u p i j).trans (Nat.pow_le_pow_right (by decide)
    (Nat.mul_le_mul_right p h))

theorem Growth.entries (u : Growth A a b) (i j : I) : A i j ≤ 2^(b+a) := by
  simpa using u 1 i j

theorem Growth.identity_add (u : Growth A a b) (i j : I) : (1+A) i j ≤ 2^(b+a+1) := by
  rw [Matrix.add_apply,Matrix.one_apply,pow_succ]
  have t := u.entries i j
  have p : 0 < 2^(b+a) := by positivity
  split <;> omega

theorem Growth.large (u : Growth A a b) {p k : ℕ} (v : p ≤ k) (i j : I) :
    (A^p) i j ≤ 2^(b+a*k) :=
  (u p i j).trans (Nat.pow_le_pow_right (by decide) (Nat.add_le_add_left (Nat.mul_le_mul_left a v) b))

theorem Growth.double (u : Growth A a b) (p : ℕ) (i j : I) :
    ((1+A)*A^p*(1+A)) i j ≤ 2^((b+a+2)+a*(p+1)) := by
  have h₀ := u.large (show p ≤ p+2 by omega) i j
  have h₁ := u.large (show p+1 ≤ p+2 by omega) i j
  have h₂ := u (p+2) i j
  rw [Matrix.add_mul,Matrix.one_mul,← pow_succ',Matrix.mul_add,Matrix.mul_one,Matrix.add_mul,
    ← pow_succ,← pow_succ,show b+a+2+a*(p+1) = b+a*(p+2)+2 by ring,pow_add (2:ℕ) _ 2]
  rw [show p+1+1 = p+2 by omega]
  simp only [Matrix.add_apply]
  omega

theorem drop_power (v : t ∈ transient (ints A)) (p : ℕ) :
    (lastFactor A t * firstFactor A t)^(p+1) = lastFactor A t * A^p * firstFactor A t := by
  have w := Action.Word.step (lastFactor A t) (firstFactor A t) rfl (factors v)
  rw [pow_succ,← Matrix.mul_assoc,w.comm_pow]

theorem Growth.delete (u : Growth A a b) (v : t ∈ transient (ints A)) :
    Growth (lastFactor A t * firstFactor A t) a (b+a+2) := by
  intro p i j
  cases p with
  | zero =>
    erw [pow_zero (lastFactor A t * firstFactor A t),Matrix.one_apply]
    split
    · exact Nat.one_le_pow _ _ (by decide)
    · exact Nat.zero_le _
  | succ p =>
    erw [drop_power v]
    exact (compare_product A t (A^p) i j).trans (u.double p i.val j.val)

end WilliamsSSE.Paper.Prescription
