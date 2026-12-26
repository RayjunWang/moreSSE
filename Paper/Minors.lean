import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Block

/-!
# The maximal-minor test for a basis of a column lattice

Multilinearity and Cramer's rule avoid appealing to a bound on a
parallel normal-form algorithm or assuming a known lattice index.
-/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Minors
open Matrix Finset

variable {I J K : Type} [Fintype I] [DecidableEq I] [Fintype J] [Fintype K]
  {Z : Matrix I J ℤ} {A : Matrix I I ℤ} {g : ℤ}

def generated (Z : Matrix I J ℤ) (x : I → ℤ) := ∃ a, Z *ᵥ a = x

def basis (Z : Matrix I J ℤ) (A : Matrix I I ℤ) :=
  A.det ≠ 0 ∧ ∀ x, generated Z x ↔ generated A x

def divides (Z : Matrix I J ℤ) (g : ℤ) := ∀ f : I → J, g ∣ (Z.submatrix id f).det

theorem mul_det (h : divides Z g) (U : Matrix J I ℤ) : g ∣ (Z*U).det := by
  let D := (detRowAlternating (R:=ℤ) (n:=I)).toMultilinearMap
  let t (i : I) (j : J) := U j i • Zᵀ j
  have e : (Z*U)ᵀ = Matrix.of (fun i => ∑ j, t i j) := by
    ext i k
    simp [t,Matrix.mul_apply,Finset.sum_apply,mul_comm]
  rw [← det_transpose,e]
  change g ∣ D (fun i => ∑ j, t i j)
  rw [MultilinearMap.map_sum D (α:=fun _ => J) t]
  apply dvd_sum
  intro f _
  change g ∣ D (fun i => (U (f i) i) • Zᵀ (f i))
  rw [MultilinearMap.map_smul_univ D (fun i => U (f i) i) (fun i => Zᵀ (f i))]
  apply dvd_mul_of_dvd_right
  change g ∣ (Z.submatrix id f)ᵀ.det
  rw [det_transpose]
  exact h f

omit [Fintype I] [DecidableEq I] [Fintype K] in
theorem columns (Z : Matrix I J ℤ) (C : Matrix I K ℤ) :
    (∀ i, generated Z (C.col i)) ↔ ∃ U, Z*U = C := by
  constructor
  · intro h
    choose u e using h
    refine ⟨Matrix.of (fun i k => u k i),?_⟩
    ext i k
    exact congrFun (e k) i
  · rintro ⟨U,rfl⟩ k
    exact ⟨U.col k,rfl⟩

omit [Fintype I] [DecidableEq I] in
theorem grows (U : Matrix J K ℤ) {x : I → ℤ} (e : generated (Z*U) x) : generated Z x := by
  obtain ⟨a,rfl⟩ := e
  exact ⟨_,mulVec_mulVec a Z U⟩

theorem solves (d : A.det ≠ 0) (x : I → ℤ) (h : ∀ i, A.det ∣ A.cramer x i) :
    generated A x := by
  choose a v using h
  have e : A.cramer x = A.det • a := funext v
  have q := A.mulVec_cramer x
  rw [e,mulVec_smul] at q
  exact ⟨a,funext fun i => mul_left_cancel₀ d (congrFun q i)⟩

theorem criterion (d : A.det ≠ 0) (p : ∀ i, generated Z (A.col i))
    (h : divides Z A.det) : basis Z A := by
  obtain ⟨U,rfl⟩ := (columns Z A).mp p
  refine ⟨d,fun x => ⟨?_,grows U⟩⟩
  rintro ⟨a,rfl⟩
  apply solves d
  intro i
  rw [cramer_apply,← mul_updateCol]
  exact mul_det h _

end WilliamsSSE.Paper.Minors
end
