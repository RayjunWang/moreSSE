import Paper.TransferSpares

/-! # The double of a ring along an arbitrary homomorphism -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Fibre
open Williams Williams.Restriction Williams.Restriction.Stable Matrix
open Williams.Congruence (Displays extend)
open Williams.Stability (pad)
open Williams.Depth (Word)
universe u
variable {R S : Type*} [CommRing R] [CommRing S]
  {n : Type u} [Fintype n] [DecidableEq n] {l : n ↪ ℕ}
  {z w : St R} {A B : Matrix n n R}
variable (φ : R →+* S)

def dbl : Subalgebra R (R × R) where
  carrier := {x | φ x.1 = φ x.2}
  algebraMap_mem' _ := rfl
  add_mem' := by
    intro x y h g
    change φ x.1 = φ x.2 at h
    change φ y.1 = φ y.2 at g
    change φ (x.1+y.1) = φ (x.2+y.2)
    rw [map_add,map_add,h,g]
  mul_mem' := by
    intro x y h g
    change φ x.1 = φ x.2 at h
    change φ y.1 = φ y.2 at g
    change φ (x.1*y.1) = φ (x.2*y.2)
    rw [map_mul,map_mul,h,g]

instance dbl_finite [IsNoetherianRing R] : Module.Finite R (dbl φ) :=
  Module.Finite.of_injective (dbl φ).val.toLinearMap Subtype.val_injective

instance dbl_noeth [IsNoetherianRing R] : IsNoetherianRing (dbl φ) :=
  IsNoetherianRing.of_finite R _

theorem dbl_dim [IsNoetherianRing R] : ringKrullDim (dbl φ) ≤ ringKrullDim R := by
  apply _root_.Order.krullDim_le_of_strictMono
    (fun P : PrimeSpectrum (dbl φ) => ⟨P.asIdeal.under R,inferInstance⟩)
  intro P Q h
  exact Ideal.IsIntegral.comap_lt_comap (R := R) (show P.asIdeal < Q.asIdeal from h)

def fst : dbl φ →+* R := (RingHom.fst R R).comp (dbl φ).val.toRingHom
def snd : dbl φ →+* R := (RingHom.snd R R).comp (dbl φ).val.toRingHom

theorem dbl_ext (x y : dbl φ) (h : fst φ x = fst φ y) (k : snd φ x = snd φ y) :
    x = y := Subtype.ext (Prod.ext h k)


theorem agrees (x : dbl φ) : φ (fst φ x) = φ (snd φ x) := x.property

end WilliamsSSE.Paper.Fibre
end
