import Paper.CoefficientMap

/-! # Evaluating the double quotient at a nilpotent element -/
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

def evalAt (t : R) : Polynomial ℤ →+* R := eval₂RingHom (Int.castRingHom R) t

theorem evalAt_X (t : R) : evalAt t X=t := by simp [evalAt]

def integerEval (e : t^N=0) : RingAt N →+* R :=
  Ideal.Quotient.lift _ (evalAt t) (descends _ (by rw [evalAt_X,e]))

theorem integerEval_tau (e : t^N=0) : integerEval e (tau N)=t := evalAt_X t

def evalMod (e : t^N=0) (u : (q:R)=0) : ModRing N q →+* R :=
  Ideal.Quotient.lift (Ideal.span {(q:RingAt N)}) (integerEval e) (by
    intro x hx
    obtain ⟨a,rfl⟩ := Ideal.mem_span_singleton.mp hx
    rw [map_mul,map_natCast,u,zero_mul])

def letter (N q : ℕ) := modOut N q (tau N)

theorem letter_pow (N q : ℕ) : (letter N q)^N=0 := by
  rw [letter,← map_pow,tau_nil,map_zero]

theorem evalMod_apply (e : t^N=0) (u : (q:R)=0) : evalMod e u (letter N q)=t :=
  integerEval_tau e

theorem evalMod_unique {f g : ModRing N q →+* R} (e : f (letter N q)=g (letter N q)) :
    f=g := by
  have w : (f.comp (modOut N q)).comp (reduce N) =
      (g.comp (modOut N q)).comp (reduce N) := by
    apply Polynomial.ringHom_ext
    · intro a
      rw [int_const,map_intCast,map_intCast]
    exact e
  apply RingHom.ext
  intro x
  obtain ⟨a,rfl⟩ := onto_mod _ _ x
  obtain ⟨P,rfl⟩ := Williams.Layer.onto _ a
  exact DFunLike.congr_fun w P

theorem characteristic (h : 0 < N) (q : ℕ) : CharP (ModRing N q) q where
  cast_eq_zero_iff m := by
    rw [← map_natCast (modOut N q),mod_ker]
    constructor
    · intro e
      have r := map_dvd (aug h) e
      rw [map_natCast,map_natCast] at r
      exact_mod_cast r
    exact map_dvd (Nat.castRingHom _)

end WilliamsSSE.Paper.Coefficients
end
