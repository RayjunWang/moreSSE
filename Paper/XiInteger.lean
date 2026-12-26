import Paper.XiScalar

/-! # Fullness and evaluation on the ring of integers -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.LatticeCharacter
open Module LinearMap NumberField
variable {R K : Type} [CommRing R] [Field K]
  {n m k N i j : ℕ} {a b c d : K} {v w : SG.Vector N}

def inclusion (K : Type) [Field K] : 𝓞 K →ₗ[ℤ] K :=
  (algebraMap (𝓞 K) K).toIntAlgHom.toLinearMap

theorem inclusion_inj (K : Type) [Field K] : Function.Injective (inclusion K) :=
  RingOfIntegers.coe_injective

theorem inclusion_full (K : Type) [Field K] [NumberField K] : Full (inclusion K) := by
  have h : Full (LinearMap.range (inclusion K)).subtype := by
    rw [full_iff,eq_top_iff,← (integralBasis K).span_eq]
    apply Submodule.span_mono
    rintro _ ⟨i,rfl⟩
    exact ⟨RingOfIntegers.basis K i,(integralBasis_apply K i).symm⟩
  simpa only [Full,Submodule.range_subtype] using h

def integer (p : IsIntegral ℤ a) : 𝓞 K := ⟨a,p⟩

theorem integer_mul (q : IsIntegral ℤ b) (r : IsIntegral ℤ c) (s : IsIntegral ℤ (b*c)) :
    integer s = integer q * integer r := rfl

theorem integral_step (t : b*c=a^k) (p : IsIntegral ℤ a)
    (q : IsIntegral ℤ b) (r : IsIntegral ℤ c) :
    integer q * integer r = integer p ^ k := by
  apply RingOfIntegers.ext
  change algebraMap (𝓞 K) K _ = algebraMap (𝓞 K) K _
  rw [map_mul,map_pow]
  exact t

def integral_system (t : b*c=a^k) (p : IsIntegral ℤ a)
    (q : IsIntegral ℤ b) (r : IsIntegral ℤ c) :=
  scalar (integer p) (integer q) (integer r) (integral_step t p q r)

theorem integral_carries (t : b*c=a^k) (p : IsIntegral ℤ a)
    (q : IsIntegral ℤ b) (r : IsIntegral ℤ c) :
    Carries (integral_system t p q r) (scalar a b c t) (inclusion K) :=
  ⟨fun _ => rfl,fun _ => rfl,fun _ => rfl⟩

end WilliamsSSE.Paper.LatticeCharacter
end
