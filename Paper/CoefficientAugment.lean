import Paper.CoefficientSeries

/-! # The first truncation is precisely constant augmentation -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Coefficients
open Williams Williams.Restriction Williams.Restriction.Stable
open Williams.Restriction.Truncation Williams.Layer
variable {R S T G J : Type} [CommRing R] [CommRing S] [CommRing T] [Group G] [Group J]
variable {t η a b : R} {i j k l p : ℕ} {α : ℕ × ℕ} {m : ℤ}
variable {f : R →+* S} {g : St R →* G} {u v z : St R}
open Layers
variable {N M D q d n j r s : ℕ} {h : 0 < N}
variable {i k : ℕ} {x : RingAt N}
open Residues
variable {v w : SG.Vector N}
open scoped Fin.CommRing Fin.NatCast
open Polynomial

def augMod (h : 0 < N) (q : ℕ) : ModRing N q →+* ZMod q :=
  evalMod (zero_pow h.ne') ((ZMod.natCast_eq_zero_iff q q).mpr (dvd_refl q))

theorem aug_letter (h : 0 < N) (q : ℕ) : augMod h q (letter N q)=0 := evalMod_apply .. 

def augBar (h : 0 < N) (q : ℕ) : Series N q →+* ZMod q :=
  (augMod h q).comp (fromSeries h q)

theorem aug_parameter (h : 0 < N) (q : ℕ) : augBar h q (parameter N q)=0 := by
  rw [augBar,RingHom.comp_apply,from_parameter,aug_letter]

theorem aug_const (h : 0 < N) (q : ℕ) (a : ZMod q) :
    augBar h q (seriesMk N q (C a))=a := by
  obtain ⟨n,rfl⟩ := ZMod.intCast_surjective a
  rw [map_intCast,map_intCast,map_intCast]

def constants (N q : ℕ) (h : 0 < N) : ZMod q →+* ModRing N q := by
  have := characteristic h q
  exact ZMod.castHom (dvd_refl q) _

theorem aug_lower (h : 0 < N) (q : ℕ) :
    (augMod (Nat.zero_lt_succ 0) q).comp (lower q (show 1 ≤ N from h)) = augMod h q := by
  apply evalMod_unique
  rw [RingHom.comp_apply,letter,lower_mod,downgrade_tau]
  exact (aug_letter _ _).trans (aug_letter _ _).symm

theorem lower_aug (h : 0 < N) (q : ℕ) :
    (constants 1 q (by decide)).comp (augMod h q)=lower q (show 1 ≤ N from h) := by
  apply evalMod_unique
  rw [RingHom.comp_apply,aug_letter,map_zero,letter,lower_mod,downgrade_tau,
    show tau 1=0 from by simpa using tau_nil 1,map_zero]

theorem relative_mod_iff (h : 0 < N) (z : St (ModRing N q)) :
    RelativeMod h z ↔ project z=1 ∧ push (augMod h q) z=1 := by
  refine and_congr_right fun _ => ⟨fun a => ?_,fun a => ?_⟩
  · rw [← aug_lower h,← pushed,a,map_one]
  rw [← lower_aug h,← pushed,a,map_one]

end WilliamsSSE.Paper.Coefficients
end
