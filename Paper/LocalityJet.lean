import Paper.LocalityLift

/-! # Low coefficients of presentations and the transformed generating lists -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Locality
open Williams Williams.StationaryTriangles WilliamsSSE.Calm WilliamsSSE.Bridge
open Matrix Polynomial WilliamsSSE.Delay WilliamsSSE.Elementary Filter
variable {I : Type} [Fintype I] [DecidableEq I] {M : Type} [AddCommGroup M] [Module Z M]
  {N m k d w H : ℕ} {A B D C E T : Block I} {a b : I → M}
  {s : I → ℤ} {P Q : Matrix I I Z}
open Williams.Restriction Williams.Restriction.Stable Williams.Restriction.Truncation
open Williams.Congruence Williams.Congruence.Slots
variable {e : I ↪ ℕ} {U V W : Matrix I I Z}

theorem agree_iff :
    Agree N P Q ↔ (Truncation.reduce (N+1)).mapMatrix P =
      (Truncation.reduce (N+1)).mapMatrix Q := by
  have t (i j : I) : Truncation.reduce (N+1) (P i j) = Truncation.reduce (N+1) (Q i j) ↔
      ∀ d ≤ N, layer P d i j = layer Q d i j := by
    change Ideal.Quotient.mk (modulus (N+1)) (P i j) =
      Ideal.Quotient.mk (modulus (N+1)) (Q i j) ↔ _
    rw [Ideal.Quotient.eq,modulus,Ideal.mem_span_singleton,X_pow_dvd_iff]
    simp only [layer,Matrix.of_apply,coeff_sub,sub_eq_zero,Nat.lt_succ_iff]
  constructor
  · exact fun h => Matrix.ext fun i j => (t i j).mpr fun d u => by rw [h d u]
  exact fun h d u => Matrix.ext fun i j => (t i j).mp
    (congrArg (fun M => M i j) h) d u

theorem Deep.agree (p : Deep N U) (P : Matrix I I Z) : Agree N P (U*P) := by
  rw [agree_iff,map_mul,p.truncated le_rfl,Matrix.one_mul]

theorem based_basis (l : C*D=1) (v : layer P 0 = 1) :
    layer (cm C*P*cm D) 0 = 1 := by
  rw [right_layer,left_layer,v,Matrix.mul_one,l]

theorem basis_model (l : C*D=1) (r : D*C=1) (p : Model P a) :
    Model (cm C*P*cm D) (Marks.cols a (cm D)) :=
  (p.row (const_mul r) (const_mul l)).column (const_mul r)

theorem basis_cols (r : C*D=1) (a : I → M) (U : Matrix I I Z) :
    Marks.cols (Marks.cols a (cm D*U*cm C)) (cm D) =
      Marks.cols (Marks.cols a (cm D)) U := by
  rw [← Bridge.cols_mul,Matrix.mul_assoc _ (cm C),const_mul (C:=C) (D:=D) r,
    Matrix.mul_one,Bridge.cols_mul]

end WilliamsSSE.Paper.Locality
end
