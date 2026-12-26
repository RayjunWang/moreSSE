import Paper.RenewalUnits

/-! # Cyclic presentations, with the cyclic module an actual quotient -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Renewal
open Williams WilliamsSSE.Bridge Polynomial Finset
variable {h k m d i : ℕ} {p : ℕ → ℕ} {f : Z}

abbrev modulus (f : Z) : Ideal Z := Ideal.span {f}
abbrev Space (f : Z) := Z ⧸ modulus f
abbrev red (f : Z) := Ideal.Quotient.mk (modulus f)

theorem reduce_smul (f a : Z) (x : Space f) : a • x = red f a * x := rfl

theorem surjective (f : Z) : Function.Surjective (red f) := Ideal.Quotient.mk_surjective

theorem vanishes (f : Z) : red f f = 0 :=
  Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr (dvd_refl _))

theorem annihilates (f : Z) (x : Space f) : f • x = 0 := by
  rw [reduce_smul,vanishes,zero_mul]

variable {M : Type} [AddCommGroup M] [Module Z M]

theorem extend (x : M) (e : f • x = 0) :
    ∃ φ : Space f →ₗ[Z] M, ∀ a : Z, φ (red f a) = a • x := by
  let g : Z →ₗ[Z] M := (LinearMap.id (R:=Z) (M:=Z)).smulRight x
  have z : modulus f ≤ LinearMap.ker g := by
    intro b t
    obtain ⟨a,rfl⟩ := Ideal.mem_span_singleton.mp t
    change (f*a) • x = 0
    rw [mul_comm,mul_smul,e,smul_zero]
  exact ⟨(modulus f).liftQ g z,fun _ => rfl⟩

theorem cyclic {I : Type} [Fintype I] [DecidableEq I] {F : Matrix I I Z} (a : I → Z)
    (i : I) (v : a i = 1) (e : Marks.cols (red f ∘ a) F = 0)
    (x : f • generators F i = 0)
    (u : ∀ j, a j • generators F i = generators F j) :
    Model F (red f ∘ a) := by
  apply model_of_inverse _ e
  · obtain ⟨φ,h⟩ := extend _ x
    exact ⟨φ,fun j => (h _).trans (u j)⟩
  intro z
  obtain ⟨b,rfl⟩ := surjective f z
  refine ⟨Pi.single i b,?_⟩
  simp [Marks.ev,Pi.single_apply,ite_smul,reduce_smul,v]

end WilliamsSSE.Paper.Renewal
end
