import Paper.BoundaryInvariant

/-! # Polynomial matrices congruent to the identity -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Boundary
open Williams Williams.Restriction Williams.Restriction.Stable
open Williams.Restriction.Truncation Williams.Congruence
open Williams.Congruence.Character Williams.Congruence.Slots
open Matrix Polynomial
variable {q k n : ℕ} {l : Fin n ↪ ℕ}
  {z w u v : St (Polynomial ℤ)}
  {A B C D : Matrix (Fin n) (Fin n) (Polynomial ℤ)}
local notation "P" => Polynomial ℤ

def domain (q n : ℕ) : Submonoid (Matrix (Fin n) (Fin n) P) where
  carrier := {A | A.det = 1 ∧ (Truncation.reduce q).mapMatrix A = 1}
  one_mem' := ⟨det_one,map_one _⟩
  mul_mem' := by
    rintro A B ⟨p,r⟩ ⟨s,t⟩
    exact ⟨by rw [det_mul,p,s,one_mul],by rw [map_mul,r,t,one_mul]⟩

theorem entries (A : domain q n) (i j : Fin n) :
    X^q ∣ A.val i j - (1 : Matrix (Fin n) (Fin n) P) i j := by
  have e : (Truncation.reduce q).mapMatrix A.val =
      (Truncation.reduce q).mapMatrix (1 : Matrix (Fin n) (Fin n) P) :=
    A.property.2.trans (map_one _).symm
  have t : Ideal.Quotient.mk (modulus q) (A.val i j) = Ideal.Quotient.mk (modulus q)
      ((1 : Matrix (Fin n) (Fin n) P) i j) := congrArg (fun M => M i j) e
  exact Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp t)

theorem based (h : 0 < q) (A : domain q n) : Elementary.layer A.val 0 = 1 := by
  have t : Elementary.layer (1 : Matrix (Fin n) (Fin n) P) 0 = 1 := by
    rw [Elementary.layer_one,if_pos rfl]
  rw [← t]
  ext i j
  change (A.val i j).coeff 0 = ((1 : Matrix (Fin n) (Fin n) P) i j).coeff 0
  rw [← sub_eq_zero,← coeff_sub]
  exact (X_pow_dvd_iff.mp (entries A i j)) 0 h

def names (n : ℕ) : Fin n ↪ ℕ := ⟨Fin.val,Fin.val_injective⟩

theorem exists_lift (h : 0 < q) (A : domain q n) :
    ∃ z, Displays (names n) z A.val := Elementary.based (based h A) A.property.1 (names n)

def lift (h : 0 < q) (A : domain q n) := (exists_lift h A).choose

theorem display (h : 0 < q) (A : domain q n) : Displays (names n) (lift h A) A.val :=
  (exists_lift h A).choose_spec

end WilliamsSSE.Paper.Boundary
end
