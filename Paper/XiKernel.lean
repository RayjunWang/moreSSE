import Paper.XiIntegral

/-! # A scalar quotient with fixed kernel -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.LatticeCharacter
open Module LinearMap NumberField
variable {K R ι : Type} [Field K] [CommRing R] [Fintype ι] [DecidableEq ι]
  {n m k N i j : ℕ} {a b c d : 𝓞 K}

theorem kernel_exact {M H : Type} [AddCommGroup M] [AddCommGroup H]
    {f : M →ₗ[ℤ] H} (s : Function.Surjective f) :
    Sequence (LinearMap.ker f).subtype f where
  inj := Subtype.val_injective
  onto := s
  middle x := ⟨fun h => ⟨⟨x,h⟩,rfl⟩,by rintro ⟨y,rfl⟩;exact y.property⟩

theorem kernel_fixed {M H : Type} [AddCommGroup M] [AddCommGroup H]
    [Module.Free ℤ M] [Module.Finite ℤ M] [Module.Free ℤ H] [Module.Finite ℤ H]
    {s : System M k} {w : System H k} {f : M →ₗ[ℤ] H}
    (hn : 0<N) (e : Function.Surjective f) (h : Carries s w f)
    (p : ∀ x, f x=0 → s.U x=x) : s.character N=w.character N := by
  have u : h.kernel.rest.U=1 := LinearMap.ext fun x => Subtype.ext (p x.val x.property)
  have r : h.kernel.rest.character N=0 := by rw [System.character,u,theta_one]
  rw [exact_character hn (kernel_exact e) h.kernel.into h,r,zero_add]

theorem Carries.of_cancel {M H : Type} [AddCommGroup M] [AddCommGroup H]
    {s : System M k} {w : System H k} {f : M →ₗ[ℤ] H}
    (p : ∀ x, f (s.A x)=w.A (f x)) (q : ∀ x, f (s.U x)=w.U (f x))
    (e : Function.Injective w.U) : Carries s w f := by
  refine ⟨p,q,fun x => e ?_⟩
  rw [← q,← Module.End.mul_apply,← Module.End.mul_apply,s.right,w.right,power_along p]

theorem column_rule [NumberField K] {M : Type} [AddCommGroup M]
    [Module.Free ℤ M] [Module.Finite ℤ M] {s : System M k} {f : M →ₗ[ℤ] 𝓞 K}
    (hn : 0<N) (e : Function.Surjective f) (z : (a:K)≠0) (t : b*c=a^k)
    (p : ∀ x, f (s.A x)=a * f x) (q : ∀ x, f (s.U x)=b * f x)
    (u : ∀ x, f x=0 → s.U x=x) : s.character N=xi N (a:K) (b:K) := by
  have w : a≠0 := RingOfIntegers.coe_ne_zero_iff.mp z
  have r : b≠0 := left_ne_zero_of_mul (t ▸ pow_ne_zero k w : b*c≠0)
  have h : Carries s (scalar a b c t) f :=
    .of_cancel p q (fun _ _ v => mul_left_cancel₀ r v)
  exact (kernel_fixed hn e h u).trans (xi_read hn a b c z t)

end WilliamsSSE.Paper.LatticeCharacter
end
