import Paper.RegisterCofactor

/-! # An explicit triangular matrix with coherent prime choices -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Machine
open Polynomial
variable {X Y Z : Type} {n f g a b : X → ℕ}
variable {Γ : View X} {Δ : View Y} {Θ : View Z}
variable {d m k r : X → ℕ}
open Matrix Minors MinorWeights
variable {A : ∀ x, Matrix (Fin (n x)) (Fin (m x)) ℤ} {c : X → ℕ}
  {u : ∀ x, Fin (n x) → Fin (m x)}

section
variable {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℤ) (u : Fin n → Fin m) (D : ℕ)

def triangularValue : Board n :=
  Matrix.of fun i j =>
    let C := columns (j.val+1) (Fin.pos (u j))
    let W := u ∘ Fin.castLE (show j.val+1≤n from j.isLt)
    C.evaluate (family A j.isLt) (D^(j.val+1)) W
      (fun q => candidate A j.isLt (gcds A j.val) q i)

theorem captures (h : HasScalar A u D) (z : D ≠ 0) (j : Fin n) :
    ∃ r : Recipe A (gcds A) j, r.count ≤ (D^(j.val+1)).primeFactors.card+1 ∧
      ∀ i, combine A j.isLt (gcds A j.val) r.select r.coeff i = triangularValue A u D i j := by
  let C := columns (j.val+1) (Fin.pos (u j))
  let W := u ∘ Fin.castLE (show j.val+1≤n from j.isLt)
  have t : Distinguished (family A j.isLt) (D^(j.val+1)) W :=
    ⟨pow_ne_zero _ z,scalar_minor h _⟩
  obtain ⟨r,q,s,b,e⟩ := C.linear _ t
  have v : ∑ i, s i * (minor A j.isLt (q i)).det = gcds A (j.val+1) := by
    rw [gcds_eq j.isLt]
    exact (e (family A j.isLt)).trans (C.value _ t)
  refine ⟨⟨r,q,s,v⟩,b,fun i => ?_⟩
  simp only [combine,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  exact e fun q => candidate A j.isLt (gcds A j.val) q i

theorem basis_value (h : HasScalar A u D) (z : D ≠ 0) :
    basis A (triangularValue A u D) := by
  choose r _ e using captures A u D h z
  have w : triangularValue A u D = triangular r := Matrix.ext fun i j => (e j i).symm
  rw [w]
  exact triangular_basis (prefix_data h z) r

end

end WilliamsSSE.Paper.Machine
end
