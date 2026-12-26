import Paper.CornerBox
import Paper.CornerVector

/-! # Bounded sets spanning the powers of a rational ideal -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Corner
open WilliamsSSE.Order
variable {E F : Type} [Ring E] [Ring F] {Λ : Subring E} {Ω : Subring F}
  {e f g x y z t : E} {n m k j h : ℕ} {π : E →+* F}
variable {O : Object Λ z e} {u v : Loop O} {I : Ideal E}
  {P : Subgroup (Loop O)}
variable [Algebra ℚ E] {s : ℕ} {o : Module.Basis (Fin s) ℚ E}
open Module WilliamsSSE.Lattice
variable {K : Submodule ℚ E} {H B r : ℕ}

def norm (s r H B : ℕ) := s*(B*(s*(H*r)))

theorem mul_size (a : Forms.ProductBound o r) (p : limited o H x) (q : limited o B y) :
    limited o (norm s r H B) (x*y) := by
  intro i
  rw [expand]
  apply dot q
  intro j
  have e : o.repr (x*o j) i = ∑ k, o.repr x k * o.repr (o k*o j) i := by
    calc
      _ = o.coord i ((∑ k, o.repr x k • o k)*o j) := by rw [o.sum_repr];rfl
      _ = _ := by simp only [Finset.sum_mul,smul_mul_assoc,map_sum,map_smul,smul_eq_mul];rfl
  rw [e]
  exact dot p (fun k => a _ _ _)

def Cover (Λ : Subring E) (o : Basis (Fin s) ℚ E) (H : ℕ) (I : Ideal E) :=
  ∀ x ∈ I, x ∈ Submodule.span ℚ {y | y ∈ I ∧ y ∈ Λ ∧ limited o H y}

theorem Cover.multiply {J : Ideal E} (a : Forms.ProductBound o r)
    (p : Cover Λ o H I) (q : Cover Λ o B J) :
    Cover Λ o (norm s r H B) (I*J) := by
  intro z h
  let K := Submodule.span ℚ {y | y ∈ I*J ∧ y ∈ Λ ∧ limited o (norm s r H B) y}
  change z ∈ K
  refine Submodule.mul_induction_on h ?_ (fun a b i j => K.add_mem i j)
  intro x hx y hy
  have w : Submodule.span ℚ {x | x ∈ I ∧ x ∈ Λ ∧ limited o H x} ≤
      K.comap (LinearMap.mulRight ℚ y) := by
    apply Submodule.span_le.mpr
    rintro u ⟨u₁,u₂,u₃⟩
    have v : Submodule.span ℚ {y | y ∈ J ∧ y ∈ Λ ∧ limited o B y} ≤
        K.comap (LinearMap.mulLeft ℚ u) := by
      apply Submodule.span_le.mpr
      rintro w ⟨w₁,w₂,w₃⟩
      exact Submodule.subset_span (s:={y | y ∈ I*J ∧ y ∈ Λ ∧ limited o (norm s r H B) y})
        ⟨Ideal.mul_mem_mul u₁ w₁,Λ.mul_mem u₂ w₂,mul_size a u₃ w₃⟩
    exact v (q y hy)
  exact w (p x hx)

def productSize (s r H : ℕ) : ℕ → ℕ
  | 0 => H
  | k+1 => norm s r (productSize s r H k) H

theorem Cover.power (a : Forms.ProductBound o r) (p : Cover Λ o H I) (k : ℕ) :
    Cover Λ o (productSize s r H k) (I^(k+1)) := by
  induction k with
  | zero => rw [Submodule.pow_one];exact p
  | succ k ih =>
    rw [Submodule.pow_succ]
    exact Cover.multiply a ih p

end WilliamsSSE.Paper.Corner
end
