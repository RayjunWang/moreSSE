import Paper.LocalityTrace

/-! # Determinant expansion in a square-zero layer -/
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

variable {Y : Matrix I I (Jet k)}

omit [Fintype I] in
theorem diag_prod (p : Thick Y) (s : Finset I) :
    (∏ i ∈ s, (1+Y i i)) = 1 + ∑ i ∈ s, Y i i := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s h ih =>
    have q : Van (∑ j ∈ s, Y j j) := .sum fun j _ => p j j
    rw [Finset.prod_insert h,Finset.sum_insert h,ih,mul_add,mul_one,add_mul,one_mul,
      (p i i).kill q,add_zero]
    exact add_assoc _ _ _

theorem Thick.det (p : Thick Y) : (1+Y).det = 1+Y.trace := by
  rw [Matrix.det_apply']
  refine (Finset.sum_eq_single 1 ?_ ?_).trans ?_
  · intro σ _ h
    obtain ⟨x,hx⟩ := not_forall.1 (mt Equiv.ext h)
    change σ x ≠ x at hx
    have h₁ := σ.injective.ne hx
    have h₂ : σ x ∈ (Finset.univ.erase x) := Finset.mem_erase.mpr ⟨hx,Finset.mem_univ _⟩
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ x),← Finset.mul_prod_erase _ _ h₂,
      ← mul_assoc ((1+Y) (σ x) x), Matrix.add_apply,Matrix.one_apply_ne hx,zero_add,
      Matrix.add_apply,Matrix.one_apply_ne h₁,zero_add,(p _ _).kill (p _ _),zero_mul,mul_zero]
  · simp
  · simpa [Matrix.trace] using diag_prod p Finset.univ

theorem realize (p : Thick F) (a : (1+F).det = 1) : Available F :=
  trace_zero p (by rw [p.det] at a; exact add_left_cancel (a.trans (add_zero 1).symm))

end WilliamsSSE.Paper.Locality
end
