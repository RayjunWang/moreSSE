import Paper.FactorPrimitive

/-! # A compact companion as a first-return expansion -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Factorial
open Williams WilliamsSSE.Bridge Polynomial
open Williams.Restriction Williams.Restriction.Stable Williams.Restriction.Truncation
open Williams.Layer Symbols
variable {N n j m k : ℕ} {u v z : Z} {R : Type} [CommRing R]
variable (a : SG.Vector N)
open Williams.PositiveDelay
variable {i d h : ℕ}

open Matrix Williams.StationaryTriangles
variable {M : Type} [AddCommGroup M] [Module Z M]
variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  {K : Type} [Semiring K]
open Williams.Components Williams.Subdivision
variable {G : ℕ → Matrix I I ℕ}

abbrev Hall (m : ℕ) (I : Type) := Fin m × I

def access (m : ℕ) (I : Type) [DecidableEq I] (n : ℕ) : Matrix I (Hall m I) ℕ :=
  Matrix.of fun i j => if n = j.1.val ∧ i = j.2 then 1 else 0

def rail (m : ℕ) (I : Type) [DecidableEq I] : Matrix (Hall m I) (Hall m I) ℕ :=
  Matrix.of fun i j => access m I (i.1.val+1) i.2 j

def exitBlock (m : ℕ) (G : ℕ → Matrix I I ℕ) : Matrix (Hall m I) I ℕ :=
  Matrix.of fun i j => G (i.1.val+1) i.2 j

omit [DecidableEq J] [Fintype J] in
theorem access_mul (U : Matrix (Hall m I) J ℕ) (i : I) (j : J) (n : ℕ) :
    (access m I n * U) i j = if h : n < m then U (⟨n,h⟩,i) j else 0 := by
  rw [Matrix.mul_apply]
  split
  · rename_i h
    rw [Finset.sum_eq_single_of_mem (⟨n,h⟩,i) (Finset.mem_univ _)]
    · simp [access]
    rintro ⟨r,t⟩ _ ne
    have v : ¬ (n=r.val ∧ i=t) := fun y => ne (Prod.ext (Fin.ext y.1.symm) y.2.symm)
    simp [access,v]
  rename_i h
  exact Finset.sum_eq_zero fun x _ => by simp [access,show n ≠ x.1.val by omega]

theorem move (n : ℕ) : access m I n * rail m I = access m I (n+1) := by
  ext i j
  rw [access_mul]
  split
  · rfl
  simp [access,show n+1 ≠ j.1.val by omega]

theorem steps (k n : ℕ) : access m I k * rail m I ^ n = access m I (k+n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ,← Matrix.mul_assoc,ih,move,add_assoc]

theorem dead (m : ℕ) (I : Type) [Fintype I] [DecidableEq I] : Nil (rail m I) := by
  refine ⟨m,?_⟩
  ext ⟨i,b⟩ j
  have w := congrFun (congrFun (steps (I:=I) (m:=m) i.val m) b) j
  rw [access_mul, dif_pos i.isLt] at w
  exact w.trans (by simp [access,show i.val+m ≠ j.1.val by omega])

def expansion (h : ∀ n, m < n → G n = 0) : Expansion G where
  R := Hall m I
  C := access m I 0
  B := exitBlock m G
  N := rail m I
  nil := dead m I
  coeff := by
    intro n
    rw [steps,zero_add]
    ext i j
    rw [access_mul]
    split
    · rfl
    rw [h (n+1) (by omega)]
    rfl

end WilliamsSSE.Paper.Factorial
end
