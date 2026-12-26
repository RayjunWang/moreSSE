import Paper.LocalityDeep

/-! # Deep changes have lifts that reduce to the identity word -/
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

theorem shear_display {i j : I} (u : i ≠ j) (z : ℤ) (d : ℕ) (e : I ↪ ℕ) :
    Displays e (root (e i) (e j) ((X:Z)^d * Polynomial.C z))
      (Delay.factor d (Matrix.single i j z)) := by
  have t : high d (Matrix.single i j z) =
      Matrix.single i j ((X:Z)^d * Polynomial.C z) := by
    ext a b
    simp [high,cm,Matrix.single_apply]
  rw [Delay.factor,t]
  exact .elementary e u _

theorem Deep.lift (p : Deep N U) (e : I ↪ ℕ) {q : ℕ} (b : q ≤ N+1) :
    ∃ z : St Z, Displays e z U ∧ push (Truncation.reduce q) z = 1 := by
  induction p with
  | one => exact ⟨1,.one _,map_one _⟩
  | shear C D _ r s i j t z d h =>
    obtain ⟨y,g⟩ := s e
    refine ⟨_,((inv_display g (const_mul r)).mul (shear_display t z d e)).mul g,?_⟩
    have zero : Truncation.reduce q (X^d * Polynomial.C z) = 0 := by
      obtain ⟨m,hm⟩ := Nat.exists_eq_add_of_le (show q ≤ d by omega)
      rw [hm,pow_add,map_mul,map_mul,show Truncation.reduce q (X^q) = 0 by
        rw [map_pow]; exact tau_nil q,zero_mul,zero_mul]
    have u : root (e i) (e j) (0:RingAt q) = 1 := (family _).zero (e.injective.ne t)
    rw [map_mul,map_mul,map_inv,push_root,zero,u,mul_one,inv_mul_cancel]
  | mul _ _ ih jh =>
    obtain ⟨x,s,y⟩ := ih
    obtain ⟨z,t,v⟩ := jh
    exact ⟨_,s.mul t,by rw [map_mul,y,v,mul_one]⟩

theorem Deep.truncated (p : Deep N U) {q : ℕ} (b : q ≤ N+1) :
    (Truncation.reduce q).mapMatrix U = 1 := by
  let e : I ↪ ℕ := (Fintype.equivFin I).toEmbedding.trans ⟨Fin.val,Fin.val_injective⟩
  obtain ⟨z,h,u⟩ := p.lift e b
  exact (projection_one _ (PolynomialCase.onto q) h).mp (by rw [u,map_one])

end WilliamsSSE.Paper.Locality
end
