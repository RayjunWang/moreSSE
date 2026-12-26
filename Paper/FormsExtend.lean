import Paper.FormsGenerators

/-! # Rational extension of a unital action of the order -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Forms.IntegralAction
open Module Matrix WilliamsSSE.Lattice WilliamsSSE.Order
open WilliamsSSE.Paper.Forms
variable {E : Type} [Ring E] [Algebra ℚ E] {Λ : Subring E}
variable {s n g : ℕ} {o : Basis (Fin s) ℚ E} {h : Integral Λ.toAddSubgroup o}

variable {B : Type} [Ring B] [Algebra ℚ B]

def extend (h : Integral Λ.toAddSubgroup o) (ρ : Λ →+* B) : E →ₗ[ℚ] B :=
  o.constr ℚ fun i => ρ (member h i)

theorem extend_at (h : Integral Λ.toAddSubgroup o) (ρ : Λ →+* B) (x : Λ) :
    extend h ρ (Λ.subtype x) = ρ x := by
  obtain ⟨a,rfl⟩ := expand_in_order h x
  simp only [map_sum,map_zsmul]
  apply Finset.sum_congr rfl
  intro i _
  rw [show Λ.subtype (member h i) = o i from rfl,extend,Basis.constr_basis]

theorem linear_test (h : Integral Λ.toAddSubgroup o) (F G : E →ₗ[ℚ] B)
    (p : ∀ a : Λ, F (Λ.subtype a) = G (Λ.subtype a)) (x : E) : F x = G x :=
  DFunLike.congr_fun (o.ext fun i => p (member h i)) x

theorem extend_mul (h : Integral Λ.toAddSubgroup o) (ρ : Λ →+* B) (x y : E) :
    extend h ρ (x*y) = extend h ρ x * extend h ρ y := by
  let f := extend h ρ
  refine linear_test h (f.comp (LinearMap.mulRight ℚ y)) ((LinearMap.mulRight ℚ (f y)).comp f)
    (fun u => ?_) x
  refine linear_test h (f.comp (LinearMap.mulLeft ℚ (Λ.subtype u)))
    ((LinearMap.mulLeft ℚ (f (Λ.subtype u))).comp f) (fun v => ?_) y
  change extend h ρ (Λ.subtype u * Λ.subtype v) = extend h ρ (Λ.subtype u) * extend h ρ (Λ.subtype v)
  rw [← map_mul,extend_at,extend_at,extend_at,map_mul]

def lift (h : Integral Λ.toAddSubgroup o) (ρ : Λ →+* B) : E →ₐ[ℚ] B :=
  AlgHom.ofLinearMap (extend h ρ) (by
    have u := extend_at h ρ 1
    rw [map_one Λ.subtype,map_one ρ] at u
    exact u) (extend_mul h ρ)

theorem lift_at (h : Integral Λ.toAddSubgroup o) (ρ : Λ →+* B) (x : Λ) :
    lift h ρ x.val = ρ x := extend_at h ρ x

end WilliamsSSE.Paper.Forms.IntegralAction
end
