import Paper.CoefficientActual

/-! # Reading the coefficient modulus in polynomial representatives -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Coefficients
open Williams Williams.Restriction Williams.Restriction.Stable
open Williams.Restriction.Truncation Williams.Layer
open Layers Residues Polynomial
open scoped Fin.CommRing Fin.NatCast
variable {N q : ℕ} {h : 0 < N} {f g : Polynomial ℤ}

def coefficients (N q : ℕ) (f g : Polynomial ℤ) :=
  ∀ k < N, (q : ℤ) ∣ f.coeff k - g.coeff k

def redSeries (N q : ℕ) := (toSeries N q).comp (modOut N q)

theorem coefficient_map (N q : ℕ) (f : Polynomial ℤ) :
    redSeries N q (reduce N f) = seriesMk N q (f.map (Int.castRingHom (ZMod q))) := by
  have e : (redSeries N q).comp (reduce N) =
      (seriesMk N q).comp (Polynomial.mapRingHom (Int.castRingHom (ZMod q))) := by
    apply Polynomial.ringHom_ext
    · intro a
      rw [show C a = (a:Polynomial ℤ) by simp,map_intCast,map_intCast]
    change toSeries N q (letter N q) =
      seriesMk N q (Polynomial.map (Int.castRingHom (ZMod q)) X)
    rw [toSeries,evalMod_apply,map_X]
    rfl
  exact DFunLike.congr_fun e f

theorem series_zero_iff (N q : ℕ) (f : Polynomial ℤ) :
    redSeries N q (reduce N f) = 0 ↔ ∀ k < N, (q : ℤ) ∣ f.coeff k := by
  rw [coefficient_map]
  refine (kills (X^N) (f.map (Int.castRingHom (ZMod q)))).trans ?_
  rw [X_pow_dvd_iff]
  simp only [coeff_map,Int.coe_castRingHom,ZMod.intCast_zmod_eq_zero_iff_dvd]

theorem divides_iff (h : 0 < N) (q : ℕ) (f g : Polynomial ℤ) :
    (q:RingAt N) ∣ reduce N f - reduce N g ↔ coefficients N q f g := by
  rw [← mod_eq,← (seriesEquiv h q).injective.eq_iff]
  change redSeries N q (reduce N f) = redSeries N q (reduce N g) ↔ _
  rw [← sub_eq_zero,← map_sub,← map_sub,series_zero_iff]
  simp only [coeff_sub,coefficients]

theorem allowed_iff (h : 0 < N) (f g : Polynomial ℤ) :
    Permitted h (reduce N f) (reduce N g) ↔ f.coeff 0 * g.coeff 0 = 0 := by
  rw [Permitted,map_mul,aug_reduce,aug_reduce,coeff_zero_eq_eval_zero,coeff_zero_eq_eval_zero]

end WilliamsSSE.Paper.Coefficients
end
