import Paper.LatticeInvariant

/-! # Presenting a finite group of prime exponent by multiplication by p -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.LatticeCharacter
open Module Matrix LinearMap
variable {M H T E : Type} [AddCommGroup M] [AddCommGroup H] [AddCommGroup T] [AddCommGroup E]
  {n m k N l : ℕ}
variable {a : System M k} {b : System H k} {c : System T k}
  {f : M →ₗ[ℤ] H} {g : H →ₗ[ℤ] T}

variable {p : ℕ}

def modPrime (p n : ℕ) : (Fin n → ℤ) →ₗ[ℤ] (Fin n → ZMod p) where
  toFun x i := (x i : ZMod p)
  map_add' x y := funext fun i => Int.cast_add _ _
  map_smul' r x := by
    funext i
    change (((r*x i : ℤ) : ZMod p))= r • (x i : ZMod p)
    rw [Int.cast_mul,zsmul_eq_mul]

def times (p : ℕ) (M : Type) [AddCommGroup M] : End ℤ M := (p:ℤ) • LinearMap.id

theorem times_int (p n : ℕ) (x : Fin n → ℤ) (i : Fin n) :
    times p (Fin n → ℤ) x i = (p:ℤ)*x i := by
  change (p:ℤ) • x i = _
  rw [zsmul_eq_mul,Int.cast_id]

theorem prime_sequence (hp : p.Prime) (n : ℕ) :
    Sequence (times p (Fin n → ℤ)) (modPrime p n) := by
  constructor
  · intro x y h
    funext i
    have t := congrFun h i
    rw [times_int,times_int] at t
    exact mul_left_cancel₀ (by exact_mod_cast hp.ne_zero : (p:ℤ) ≠ 0) t
  · intro y
    obtain ⟨f,r⟩ := Classical.axiomOfChoice (fun i => ZMod.intCast_surjective (y i))
    exact ⟨f,funext r⟩
  intro y
  constructor
  · intro h
    have t (i : Fin n) : (p:ℤ) ∣ y i :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (congrFun h i)
    obtain ⟨x,s⟩ := Classical.axiomOfChoice t
    exact ⟨x,funext fun i => (times_int p n x i).trans (s i).symm⟩
  rintro ⟨x,rfl⟩
  exact funext fun i => (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr ⟨x i,times_int _ _ _ _⟩

theorem presentModule [Fact p.Prime] [Module (ZMod p) M] [Module.Finite (ZMod p) M]
    (hp : p.Prime) :
    ∃ (n : ℕ) (f : (Fin n → ℤ) →ₗ[ℤ] M), Sequence (times p (Fin n → ℤ)) f := by
  let n := finrank (ZMod p) M
  let bs : Basis (Fin n) (ZMod p) M := Module.finBasis (ZMod p) M
  let e : (Fin n → ZMod p) ≃ₗ[ZMod p] M := bs.equivFun.symm
  let g := e.toLinearMap.restrictScalars ℤ
  have s := prime_sequence hp n
  refine ⟨n,g.comp (modPrime p n),s.inj,?_,?_⟩
  · intro y
    obtain ⟨v,rfl⟩ := e.surjective y
    obtain ⟨z,rfl⟩ := s.onto v
    exact ⟨z,rfl⟩
  intro y
  change e (modPrime p n y)=0 ↔ _
  rw [map_eq_zero_iff e e.injective,s.middle]

theorem presentation [Finite M] (hp : p.Prime) (h : ∀ x : M, p • x=0) :
    ∃ (n : ℕ) (f : (Fin n → ℤ) →ₗ[ℤ] M), Sequence (times p (Fin n → ℤ)) f := by
  have fact : Fact p.Prime := ⟨hp⟩
  let m : Module (ZMod p) M := AddCommGroup.zmodModule h
  have b : Module.Finite (ZMod p) M := Module.Finite.of_finite
  exact @presentModule M _ p fact m b hp

end WilliamsSSE.Paper.LatticeCharacter
end
