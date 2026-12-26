import Paper.AlgorithmScalar

/-! # Finite reachability, residues and the integer orbit predicate -/
set_option autoImplicit false
namespace WilliamsSSE.Paper.IntegerAlgorithm
open Matrix Finset
open _root_.WilliamsSSE.Paper.PerronTest _root_.WilliamsSSE.Paper.Orbit
open _root_.WilliamsSSE.Paper.IntegralDet (tabulate tabulate_eq matrix matrix_eq)
open Williams.PositiveDelay (ints)
variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  {d k e m n t a b c h D : ℕ} {A : Matrix I I ℕ} {y : I → ℤ}

def hasPath (A : Matrix I I ℕ) (i j : I) : Decidable (Path A i j) :=
  decidable_of_iff (∃ n : Fin (Fintype.card I), powers A n.val i j ≠ 0)
    (by simp only [Orbit.Path,powers_eq])

@[instance_reducible] def enumerate (A : Matrix I I ℕ) (i : I) : Fintype (ClassAt A i) :=
  letI _f : DecidablePred (fun j => Path A i j ∧ Path A j i) := fun j =>
    @instDecidableAnd _ _ (hasPath A i j) (hasPath A j i)
  Subtype.fintype _

def select (B : Matrix I I ℕ) (z : I → ℤ) (a b : ℕ) (i : I) : Bool :=
  letI := enumerate B i
  phase (inside B i) B z Subtype.val a b a

theorem select_eq (B : Matrix I I ℕ) (z : I → ℤ) (a b : ℕ) (i : I) :
    select B z a b i = phaseTest (inside B i) B z Subtype.val a b a := by
  have v : enumerate B i = (inferInstance : Fintype (ClassAt B i)) := Subsingleton.elim _ _
  unfold select
  rw [v,phase_eq]

def orbit (A : Matrix I I ℕ) (y : I → ℤ) (a b : ℕ) : Bool :=
  let d := Fintype.card I
  decide (∀ i, ∀ p : Fin (d+1), 0 < p.val → powers A p.val i i ≠ 0 →
    ∀ t : Fin p.val, select (powers A p.val) (column A y t.val) (width d a) (inputWidth d a b) i = true)

theorem orbit_eq (A : Matrix I I ℕ) (y : I → ℤ) (a b : ℕ) :
    orbit A y a b = orbitTest A y a b := by
  apply Bool.eq_iff_iff.mpr
  unfold orbit orbitTest
  rw [decide_eq_true_eq,decide_eq_true_eq]
  simp only [powers_eq,column_eq,select_eq,residueTest]

theorem orbit_iff (g : Input A y a b) :
    orbit A y a b = true ↔ ∃ t, 0 ≤ ints A ^ t *ᵥ y := by
  rw [orbit_eq,orbit_test g]

end WilliamsSSE.Paper.IntegerAlgorithm
