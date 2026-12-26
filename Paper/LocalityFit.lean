import Paper.LocalityDet

/-! # Improving agreement of presentations without touching the short periods -/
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
variable {F G : Matrix I I (Jet (N+1))} {x : Jet (N+1)}

theorem difference (h : Agree N P Q) :
    Thick ((red N).mapMatrix P - (red N).mapMatrix Q) := by
  rw [agree_iff] at h
  intro i j
  have t := congrArg (fun B => B i j) h
  change Ideal.Quotient.mk (modulus (N+1)) (P i j) =
    Ideal.Quotient.mk (modulus (N+1)) (Q i j) at t
  rw [Ideal.Quotient.eq,modulus,Ideal.mem_span_singleton] at t
  change tau _ ^ (N+1) ∣ red N (P i j) - red N (Q i j)
  obtain ⟨q,w⟩ := t
  rw [← map_sub,w,map_mul,map_pow]
  exact dvd_mul_right _ _

theorem unit_inverse {R : Type} [CommRing R] {A : Matrix I I R} {a : R}
    (g : a * A.det = 1) : ∃ B, A*B=1 ∧ B*A=1 := by
  refine ⟨a • A.adjugate,?_,?_⟩
  · rw [Matrix.mul_smul,mul_adjugate,smul_smul,g,one_smul]
  · rw [Matrix.smul_mul,adjugate_mul,smul_smul,g,one_smul]

theorem inverse (b : layer Q 0 = 1) (N : ℕ) :
    ∃ B : Matrix I I (Jet (N+1)),
      (red N).mapMatrix Q * B = 1 ∧ B * (red N).mapMatrix Q = 1 := by
  obtain ⟨z,s⟩ := polynomial_inverse ((N+1)+(N+1)) (Detection.det_initial b)
  let A := (red N).mapMatrix Q
  have g : red N z * A.det = 1 := by
    rw [mul_comm,← RingHom.map_det,← map_mul]; exact s
  exact unit_inverse g

theorem improve (b : layer Q 0 = 1) (h : Agree N P Q) (det : P.det = Q.det) :
    ∃ U : Matrix I I Z, Deep N U ∧ (red N).mapMatrix P = (red N).mapMatrix (U*Q) := by
  obtain ⟨B,l,r⟩ := inverse b N
  let F := ((red N).mapMatrix P - (red N).mapMatrix Q) * B
  have eq : 1+F = (red N).mapMatrix P * B := by
    unfold F
    rw [Matrix.sub_mul,l]
    abel
  have d : (1+F).det = 1 := by
    rw [eq,Matrix.det_mul,← RingHom.map_det,det,RingHom.map_det,← Matrix.det_mul,l,det_one]
  obtain ⟨U,q,s⟩ := (realize ((difference h).right B) d).get
  refine ⟨U,q,?_⟩
  rw [map_mul,s,eq,Matrix.mul_assoc,r,Matrix.mul_one]

end WilliamsSSE.Paper.Locality
end
