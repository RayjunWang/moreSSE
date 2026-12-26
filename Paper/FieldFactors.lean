import Paper.FieldStable

/-! # Annihilator divisibility along a rational filtration -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.LatticeCharacter
open Module LinearMap Polynomial
variable {M H T K : Type} [AddCommGroup M] [Module ℚ M]
  [AddCommGroup H] [Module ℚ H] [AddCommGroup T] [Module ℚ T]
  {n k N : ℕ} {s : System M k} {b : System H k} {c : System T k}
  {f : M →ₗ[ℚ] H} {g : H →ₗ[ℚ] T} {S : Submodule ℚ M} {v : SG.Vector N}

theorem along_polynomial {A : End ℚ M} {B : End ℚ H}
    (q : ∀ x, f (A x)=B (f x)) (p : ℚ[X]) (x : M) :
    f (aeval A p x)=aeval B p (f x) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add,map_add,LinearMap.add_apply,LinearMap.add_apply,map_add,hp,hq]
  | monomial n d =>
    rw [aeval_monomial,aeval_monomial]
    change f (d • ((A^n) x))=d • ((B^n) (f x))
    rw [map_smul,Primary.along q]

theorem Stable.first_dvd (p : Stable s S) :
    minpoly ℚ p.first.time ∣ minpoly ℚ s.time := by
  apply minpoly.dvd
  apply LinearMap.ext
  intro x
  apply S.subtype_injective
  rw [along_polynomial (A:=p.first.time) (B:=s.time) (f:=S.subtype) p.incl.time,
    minpoly.aeval,LinearMap.zero_apply,LinearMap.zero_apply,map_zero]

theorem Stable.last_dvd (p : Stable s S) :
    minpoly ℚ p.last.time ∣ minpoly ℚ s.time := by
  apply minpoly.dvd
  apply LinearMap.ext
  intro x
  obtain ⟨y,rfl⟩ := S.mkQ_surjective x
  rw [← along_polynomial (A:=s.time) (B:=p.last.time) (f:=S.mkQ) p.out.time,
    minpoly.aeval,LinearMap.zero_apply,LinearMap.zero_apply,map_zero]

variable [FiniteDimensional ℚ M]

theorem preimage_mem {A : End ℚ M} (e : Function.Injective A)
    (h : ∀ x ∈ S, A x ∈ S) {x : M} (p : A x ∈ S) : x ∈ S := by
  have g : S.comap A = S ⊔ LinearMap.ker A :=
    LinearMap.comap_eq_sup_ker_of_disjoint h (by rw [LinearMap.ker_eq_bot.mpr e];simp)
  rw [LinearMap.ker_eq_bot.mpr e,sup_bot_eq] at g
  exact (show S.comap A ≤ S from g.le) p

theorem Stable.det [Field K] [Algebra ℚ K] (p : Stable s S) (α : K) :
    Primary.primaryDet α s.commute_up =
      Primary.primaryDet α p.first.commute_up * Primary.primaryDet α p.last.commute_up :=
  (sub_exact S).extend_det α p.first.commute_up s.commute_up p.last.commute_up
    p.incl.time p.out.time p.incl.up p.out.up

end WilliamsSSE.Paper.LatticeCharacter
end
