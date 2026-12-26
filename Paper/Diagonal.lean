import Paper.Triangular
import Paper.Sparse

/-! # Constructing a triangular basis when a scalar identity is present -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Minors
open Matrix Finset
open MinorWeights (Distinguished divisor)

variable {r k i d : ℕ} {J : Type}
  {Z : Matrix (Fin r) J ℤ} {w : Fin r → J}

/-- Indices of the scalar identity in the generating matrix. -/
def HasScalar (Z : Matrix (Fin r) J ℤ) (w : Fin r → J) (D : ℕ) :=
  ∀ u v, Z u (w v) = if u=v then (D:ℤ) else 0

def family (Z : Matrix (Fin r) J ℤ) (h : k ≤ r) (f : Fin k → J) := (minor Z h f).det

theorem scalar_minor {D : ℕ} (a : HasScalar Z w D) (h : k ≤ r) :
    family Z h (w ∘ Fin.castLE h) = (D^k:ℕ) := by
  have e : minor Z h (w ∘ Fin.castLE h) = (D:ℤ) • (1 : Matrix (Fin k) (Fin k) ℤ) := by
    ext u v
    rw [minor,submatrix_apply,Function.comp_apply,a,Matrix.smul_apply,smul_eq_mul,one_apply]
    by_cases p : u = v
    · simp [p]
    · have q : Fin.castLE h u ≠ Fin.castLE h v := fun z =>
        p (Fin.ext (congrArg (@Fin.val r) z))
      simp [p,q]
  rw [family,e,det_smul,Fintype.card_fin,det_one,mul_one,Nat.cast_pow]

variable [Fintype J]

def gcds (Z : Matrix (Fin r) J ℤ) (k : ℕ) : ℤ :=
  if h : k ≤ r then ↑(divisor (family Z h)) else 0

theorem gcds_eq (h : k ≤ r) : gcds Z k = (divisor (family Z h):ℤ) := by
  rw [gcds,dif_pos h]

theorem prefix_data {D : ℕ} (a : HasScalar Z w D) (hd : D ≠ 0) :
    Divisors Z (gcds Z) where
  start := by
    rw [gcds_eq (Nat.zero_le _)]
    have e : Distinguished (family Z (Nat.zero_le _)) (D^0) (w ∘ Fin.castLE (Nat.zero_le r)) :=
      ⟨pow_ne_zero _ hd,scalar_minor a _⟩
    have t := e.dvd
    rw [pow_zero,Nat.dvd_one] at t
    rw [t,Nat.cast_one]
  nz k h := by
    rw [gcds_eq h]
    have e : Distinguished (family Z h) (D^k) (w ∘ Fin.castLE h) :=
      ⟨pow_ne_zero _ hd,scalar_minor a _⟩
    exact Int.natCast_ne_zero.mpr e.pos
  divides k h := by
    rw [gcds_eq h]
    exact fun f => MinorWeights.divides (family Z h) f

theorem powers (d k : ℕ) : (d^k).primeFactors ⊆ d.primeFactors := by
  by_cases e : k=0
  · simp [e]
  · rw [Nat.primeFactors_pow d e]

theorem short_recipe (a : HasScalar Z w (d^i)) (hd : d ≠ 0) (j : Fin r) :
    ∃ t : Recipe Z (gcds Z) j, t.count ≤ Nat.clog 2 d + 1 := by
  have e : Distinguished (family Z j.isLt) ((d^i)^(j.val+1)) (w ∘ Fin.castLE j.isLt) :=
    ⟨pow_ne_zero _ (pow_ne_zero _ hd),scalar_minor a _⟩
  obtain ⟨n,t,c,b,h⟩ := MinorWeights.sparse e
  refine ⟨⟨n,t,c,?_⟩,?_⟩
  · rw [gcds_eq j.isLt]
    exact h
  · have u := Finset.card_le_card ((powers (d^i) (j.val+1)).trans (powers d i))
    exact b.trans (Nat.add_le_add_right (u.trans (MinorWeights.prime_count hd)) 1)

theorem build (a : HasScalar Z w (d^i)) (hd : d ≠ 0) :
    ∃ t : ∀ j, Recipe Z (gcds Z) j, (∀ j, (t j).count ≤ Nat.clog 2 d + 1) ∧
      basis Z (triangular t) ∧ (triangular t).IsLowerTriangular ∧ (triangular t).det = gcds Z r := by
  choose t p using short_recipe a hd
  have z := prefix_data a (pow_ne_zero _ hd)
  exact ⟨t,p,triangular_basis z t,is_triangular z t,determinant z t⟩

end WilliamsSSE.Paper.Minors
end
