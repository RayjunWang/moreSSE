import Paper.ClearingDelay
import Paper.StableRange

/-! # Rational row images and eventual integrality -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Clearing
open Williams.PositiveDelay Williams.Components Matrix
variable {I J P : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
  {A : Matrix I I ℕ} {B : Matrix J J ℕ} {U : Matrix I J ℕ} {V : Matrix J I ℕ}
  {C : Matrix I I ℤ} {D : Matrix J J ℤ} {Z : Matrix I J ℤ} {Y : Matrix J I ℤ}
  {q k n m a b d : ℕ}
variable [PartialOrder P] {r : I → P} {s : J → P}
  {E : Type} [Fintype E] {l : E → P}
  {π : Matrix I I ℚ} {ρ : Matrix J J ℚ}
  {X : Matrix I J ℚ} {W : Matrix J I ℚ}
  {x : I → ℚ}

def rat (Z : Matrix I J ℤ) : Matrix I J ℚ := Z.map (Int.castRingHom ℚ)
def step (A : Matrix I I ℕ) := rat (ints A)
def Integral (x : I → ℚ) := ∀ i, ∃ z : ℤ, x i = (z:ℚ)
def rowOf (X : Matrix I J ℚ) (i : I) := fun j => X i j

omit [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J] in
theorem rat_inj {R T : Matrix I J ℤ} (e : rat R = rat T) : R = T := by
  ext i j
  have a : (R i j:ℚ) = (T i j:ℚ) := congrArg (fun X : Matrix I J ℚ => X i j) e
  exact_mod_cast a

omit [Fintype I] [Fintype E] [DecidableEq I] [DecidableEq J] in
theorem rat_mul (Z : Matrix I J ℤ) (Q : Matrix J E ℤ) : rat (Z*Q) = rat Z * rat Q :=
  Matrix.map_mul

theorem rat_pow (C : Matrix I I ℤ) (n : ℕ) : rat (C^n) = rat C ^ n :=
  map_pow ((Int.castRingHom ℚ).mapMatrix) C n

omit [Fintype I] [Fintype E] [DecidableEq I] [DecidableEq J] in
theorem row_mul (X : Matrix I J ℚ) (H : Matrix J E ℚ) (i : I) :
    rowOf (X*H) i = rowOf X i ᵥ* H := rfl

omit [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J] in
theorem Integral.of_rat (Z : Matrix I J ℤ) (i : I) : Integral (rowOf (rat Z) i) :=
  fun j => ⟨Z i j,rfl⟩

omit [Fintype J] [DecidableEq I] [DecidableEq J] in
theorem Integral.mul (h : Integral x) (Z : Matrix I J ℤ) : Integral (x ᵥ* rat Z) := by
  choose u hu using h
  intro j
  refine ⟨∑ i, u i * Z i j,?_⟩
  simp only [vecMul,dotProduct,hu,Int.cast_sum,Int.cast_mul]
  rfl

theorem Integral.later (h : Integral (x ᵥ* step A ^ a)) (e : a ≤ b) :
    Integral (x ᵥ* step A ^ b) := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le e
  rw [pow_add,← vecMul_vecMul,step,← rat_pow (ints A) m]
  exact h.mul _

omit [DecidableEq I] in
theorem eventual_rows (H : ∀ i, ∃ n : ℕ, Integral (rowOf X i ᵥ* step B ^ (q*n))) :
    ∃ N, ∀ n ≥ N, ∃ Z : Matrix I J ℤ, rat Z = X * step B ^ (q*n) := by
  choose f hf using H
  refine ⟨Finset.univ.sup f,?_⟩
  intro n hn
  have eq (i : I) : Integral (rowOf (X * step B ^ (q*n)) i) :=
    (hf i).later (Nat.mul_le_mul_left q
      ((Finset.le_sup (f := f) (Finset.mem_univ i)).trans hn))
  unfold Integral rowOf at eq
  choose H hH using eq
  exact ⟨H,Matrix.ext fun i j => (hH i j).symm⟩

end WilliamsSSE.Paper.Clearing
end
