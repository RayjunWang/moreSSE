import Paper.CentralCompanion

/-! # Polynomials for the cyclic coordinates -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Central
open Polynomial
variable {n d : ℕ} {g : Fin n → ℤ} {R : Type} [CommRing R] {z : R}

def lower (g : Fin n → ℤ) : ℤ[X] := ∑ i, C (g i) * X^i.val

def polynomial (g : Fin n → ℤ) : ℤ[X] := X^n - lower g

theorem lower_degree (g : Fin n → ℤ) (s : 0 < n) : (lower g).natDegree < n := by
  suffices (lower g).natDegree ≤ n-1 from by omega
  apply natDegree_sum_le_of_forall_le
  intro i _
  apply (natDegree_C_mul_le _ _).trans
  rw [natDegree_X_pow]
  omega

theorem monic_poly (g : Fin n → ℤ) (s : 0 < n) : (polynomial g).Monic := by
  apply monic_X_pow_sub
  rw [← degree_X_pow (R := ℤ)]
  exact degree_lt_degree (by rw [natDegree_X_pow];exact lower_degree g s)

theorem degree_poly (g : Fin n → ℤ) (s : 0 < n) : (polynomial g).natDegree=n := by
  rw [polynomial,natDegree_sub_eq_left_of_natDegree_lt, natDegree_X_pow]
  rw [natDegree_X_pow]
  exact lower_degree g s

theorem eval_poly {S : Type} [CommRing S] [Algebra R S] (x : S) :
    aeval x ((polynomial g).map (algebraMap ℤ R))=0 ↔ Relation g x := by
  rw [polynomial,lower,Relation]
  simp [Polynomial.map_sum,sub_eq_zero]

theorem eval_base (x : R) :
    ((polynomial g).map (algebraMap ℤ R)).IsRoot x ↔ Relation g x := by
  rw [IsRoot,← coe_aeval_eq_eval]
  exact eval_poly x


end WilliamsSSE.Paper.Central
end

