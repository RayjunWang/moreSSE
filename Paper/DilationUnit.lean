import Paper.DilationCyclic
import Paper.DilationSubstitute

/-! # Pulling back all automorphisms of a cyclic module -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Dilation.Scalar
open Williams WilliamsSSE.Bridge Polynomial Finset
open Williams.Restriction Williams.Restriction.Stable Williams.Congruence Matrix
open Williams.Congruence.Slots Williams.Restriction.Truncation
open WilliamsSSE.Rotation
open Williams.Layer Williams.PositiveDelay
open Renewal
variable {k c m N : ℕ} {f u v a g : Z}

theorem endomorphism (φ : Space f →ₗ[Z] Space f) : φ = times (φ 1) := by
  apply LinearMap.ext
  intro x
  obtain ⟨u,rfl⟩ := Renewal.surjective _ x
  have w : u • (1 : Space f) = Renewal.red f u := by rw [reduce_smul,mul_one]
  calc
    φ (Renewal.red f u) = φ (u • (1 : Space f)) := congrArg φ w.symm
    _ = _ := by rw [map_smul,reduce_smul,mul_comm,times_apply]

theorem pull (h : f = 1+(c:Z)*g)
    {φ : Space (substY c f) →ₗ[Z] Space (substY c f)} (s : Function.Bijective φ) :
    ∃ u v a : Z, u*v=1+a*f ∧
      φ = times (Renewal.red (substY c f) (substY c u)) := by
  let e := quotientEquiv h
  obtain ⟨x,t⟩ := s.2 1
  obtain ⟨u,hu⟩ := Renewal.surjective f (e.symm (φ 1))
  obtain ⟨v,hv⟩ := Renewal.surjective f (e.symm x)
  have w : φ 1 * x = 1 := by
    rw [endomorphism φ] at t
    exact t
  have r : Renewal.red f (u*v-1) = 0 := by
    rw [map_sub,map_one,map_mul,hu,hv,← map_mul,w,map_one,sub_self]
  obtain ⟨a,w⟩ := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp r)
  refine ⟨u,v,a,by rw [mul_comm a,← w];abel,?_⟩
  have b : Renewal.red (substY c f) (substY c u) = φ 1 :=
    (congrArg e hu).trans (e.apply_symm_apply _)
  rw [b]
  exact endomorphism _

theorem lift_zero (hn : 0 < N) (hk : N ≤ k) (b : Multiple N c) (q : f.coeff 0 = 1)
    (h : f = 1+(c:Z)*g)
    {φ : Space (substY c f) →ₗ[Z] Space (substY c f)} (s : Function.Bijective φ) :
    ∃ t : Lifts ids k (diag (substY c f)) (diag (substY c f))
        (φ ∘ marks (substY c f)) (marks (substY c f)),
      push (downgrade hk) (t.relative (hn.trans_le hk)) = 1 := by
  obtain ⟨u,v,a,z,rfl⟩ := pull h s
  obtain ⟨U,t⟩ := (stableL u v) ids
  obtain ⟨V,w⟩ := (unitPair q z).right ids
  change Displays ids V (J f u a v) at w
  obtain ⟨r,p⟩ := inverse_at k q
  refine ⟨unitLift ((value_at_zero c f).trans q) (changed_pair c z) (changed_balance c p)
    _ _ (new_L c t) (new_J c q z w),?_⟩
  rw [change_word c (hn.trans_le hk) q z p t w]
  exact down_change hk hn _ b ((unitLift q z p U V t w).central _)

/-- All automorphisms of the substituted module have zero character.
The integer matrix presentation is allowed to have arbitrary size. -/
theorem scalar (hn : 0 < N) (b : Multiple N c) (q : f.coeff 0 = 1)
    (h : f = 1+(c:Z)*g) {A : Matrix (Fin m) (Fin m) ℤ}
    {x : Fin m → Space (substY c f)} (t : Model (turn A) x)
    {φ : Space (substY c f) →ₗ[Z] Space (substY c f)} (s : Function.Bijective φ) :
    price (SG.rule N) A A (φ ∘ x) x = 0 := by
  obtain ⟨z,w⟩ := lift_zero hn (show N ≤ (N+1)+(N+1) by omega) b q h s
  have r := Layers.compare_action hn (Nat.lt_succ_self _) (Renewal.based
    ((value_at_zero c f).trans q)) (diagonal_model _) s z t
  apply (Layers.encode_bijective hn).1
  rw [Layers.encode_zero]
  exact Subtype.ext (r.trans w)

end WilliamsSSE.Paper.Dilation.Scalar
end
