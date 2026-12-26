import Paper.CoefficientUniversal

/-! # Interchanging coefficient reduction and truncation -/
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

def Series (N q : ℕ) := Polynomial (ZMod q) ⧸ Ideal.span {(X:Polynomial (ZMod q))^N}

instance (N q : ℕ) : CommRing (Series N q) :=
  inferInstanceAs (CommRing (Polynomial (ZMod q) ⧸ Ideal.span {(X:Polynomial (ZMod q))^N}))

def seriesMk (N q : ℕ) : Polynomial (ZMod q) →+* Series N q := killIdeal (X^N)

def parameter (N q : ℕ) := seriesMk N q X

theorem parameter_pow (N q : ℕ) : parameter N q ^ N = 0 := by
  rw [parameter,← map_pow]
  exact (kills _ _).mpr (dvd_refl _)

theorem series_zero (N q : ℕ) : (q:Series N q)=0 := by
  rw [← map_natCast (seriesMk N q),← map_natCast (C:ZMod q →+* Polynomial (ZMod q)),
    (ZMod.natCast_eq_zero_iff q q).mpr (dvd_refl q),map_zero,map_zero]

def toSeries (N q : ℕ) : ModRing N q →+* Series N q :=
  evalMod (parameter_pow N q) (series_zero N q)

def fromSeries (h : 0 < N) (q : ℕ) : Series N q →+* ModRing N q := by
  have := characteristic h q
  refine Ideal.Quotient.lift (Ideal.span {(X:Polynomial (ZMod q))^N})
    (eval₂RingHom (ZMod.castHom (dvd_refl q) (ModRing N q)) (letter N q)) ?_
  intro x e
  obtain ⟨a,rfl⟩ := Ideal.mem_span_singleton.mp e
  rw [map_mul,map_pow]
  simp [letter_pow]

theorem from_parameter (h : 0 < N) (q : ℕ) :
    fromSeries h q (parameter N q) = letter N q := by
  have := characteristic h q
  exact eval₂_X (f:=ZMod.castHom (dvd_refl q) (ModRing N q)) (x:=letter N q)

theorem series_unique {f g : Series N q →+* R} (e : f (parameter N q)=g (parameter N q)) :
    f=g := by
  have w : f.comp (seriesMk N q) = g.comp (seriesMk N q) := by
    apply Polynomial.ringHom_ext
    · intro a
      obtain ⟨b,rfl⟩ := ZMod.intCast_surjective a
      rw [map_intCast,map_intCast,map_intCast]
    exact e
  apply RingHom.ext
  intro x
  obtain ⟨P,rfl⟩ := (show Function.Surjective (seriesMk N q) from
    Ideal.Quotient.mk_surjective (I:=Ideal.span {X^N})) x
  exact DFunLike.congr_fun w P

def seriesEquiv (h : 0 < N) (q : ℕ) : ModRing N q ≃+* Series N q :=
  RingEquiv.ofRingHom (toSeries N q) (fromSeries h q)
    (series_unique (by rw [RingHom.comp_apply,from_parameter,toSeries,evalMod_apply];rfl))
    (evalMod_unique (by rw [RingHom.comp_apply,toSeries,evalMod_apply,from_parameter];rfl))

end WilliamsSSE.Paper.Coefficients
end
