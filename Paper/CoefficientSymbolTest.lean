import Paper.CoefficientDigits
import Paper.ScanExact

/-! # Necessary and sufficient precision on symbols and rectangular pairs -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Coefficients
open Williams Williams.Restriction Williams.Restriction.Stable
open Williams.Restriction.Truncation Williams.Layer
open Layers Residues Polynomial
open scoped Fin.CommRing Fin.NatCast
variable {N q : ℕ} {h : 0 < N} {f g : Polynomial ℤ}

def OnPolynomials (h : 0 < N) (i : Fin N) (q : ℕ) :=
  ∀ f g r s : Polynomial ℤ,
    f.coeff 0 * g.coeff 0 = 0 → r.coeff 0 * s.coeff 0 = 0 →
    coefficients N q r f → coefficients N q s g →
    digit h (reduce N r) (reduce N s) i = digit h (reduce N f) (reduce N g) i

theorem polynomial_iff (h : 0 < N) (i : Fin N) :
    OnPolynomials h i q ↔ Uniform h i q := by
  constructor
  · intro p x y z t
    have e : Function.Surjective (reduce N) := Ideal.Quotient.mk_surjective
    obtain ⟨f,rfl⟩ := e x
    obtain ⟨g,rfl⟩ := e y
    obtain ⟨r,rfl⟩ := e z
    obtain ⟨s,rfl⟩ := e t
    rw [allowed_iff,allowed_iff,divides_iff h,divides_iff h]
    exact p f g r s
  · intro p f g r s
    rw [← allowed_iff h,← allowed_iff h,← divides_iff h,← divides_iff h]
    exact fun a b u v => p a b u v

theorem exact_precision (h : 0 < N) (i : Fin N) (e : 0 < i.val) :
    (OnPolynomials h i q ↔ bound (i.val+1) ∣ q) ∧
    (Scan.StableAt h i q ↔ bound (i.val+1) ∣ q) :=
  ⟨(polynomial_iff h i).trans (Residues.exact_modulus h e),Scan.exact_modulus h e⟩

theorem common_precision (h : 0 < N) :
    ((∀ i, OnPolynomials h i q) ↔ common N ∣ q) ∧
    ((∀ i, Scan.StableAt h i q) ↔ common N ∣ q) := by
  simp only [polynomial_iff h,Residues.common_iff h,Scan.common_iff h,and_self]

end WilliamsSSE.Paper.Coefficients
end
