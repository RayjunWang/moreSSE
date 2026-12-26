import Paper.TransportResult

/-! # Natural weighted edges in polynomial presentations -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Transport
open Williams Williams.Restriction Williams.Restriction.Stable
open Williams.Restriction.Truncation Williams.Layer
open Williams.Congruence Williams.Congruence.Slots WilliamsSSE.Bridge
open Williams.StationaryTriangles Layers SchurLift
variable {n N k K : ℕ} {e : Fin n ↪ ℕ} {h : 0 < N}
  {M : Type} [AddCommGroup M] [Module Z M]
  {P Q D : Matrix (Fin n) (Fin n) Z} {a b c : Fin n → M}
  {U V W : St (RingAt N)} {v w : SG.Vector N}
open Matrix Finset
variable {m d l : ℕ} {X : Fin m ↪ Fin n} {Y : Fin d ↪ Fin n}
  {T : Fin l ↪ Fin n} {R : Type} [CommRing R]
variable {A : Matrix (Fin m) (Fin d) ℤ} {C : Matrix (Fin d) (Fin m) ℤ}
  {a₀ : Fin m → M} {b₀ : Fin d → M}
variable {B : Matrix (Fin m) (Fin m) ℤ} {F : Matrix (Fin d) (Fin d) ℤ}
  {G : Matrix (Fin l) (Fin l) ℤ} {c₀ : Fin l → M} {z z' : SG.Vector N}

open Signed Williams.Components Williams.PositiveDelay Williams.Rounding Williams.Crossing
open Williams.Subdivision Williams.Action Williams.Rounding.Hub
open Filter WilliamsSSE.Delay
variable {E : Mat m m} {J : Mat d d}
variable {i j p q : Fin n} {L : Matrix (Fin n) (Fin n) Z} {x y : Z}

def Edge (x : Z) : Prop := x.coeff 0=0 ∧ ∀ l, 0 ≤ x.coeff l

theorem Edge.zero : Edge 0 := by simp [Edge]

theorem Edge.add (u : Edge x) (v : Edge y) : Edge (x+y) := by
  refine ⟨by simp [u.1,v.1],fun l => ?_⟩
  rw [Polynomial.coeff_add]
  exact add_nonneg (u.2 l) (v.2 l)

theorem Edge.mul (u : Edge x) (v : Edge y) : Edge (x*y) := by
  refine ⟨by simp [u.1],fun l => ?_⟩
  rw [Polynomial.coeff_mul]
  exact sum_nonneg fun z _ => mul_nonneg (u.2 _) (v.2 _)

theorem Edge.power (t : 0 < k) : Edge ((Polynomial.X:Z)^k) := by
  simp only [Edge,Polynomial.coeff_X_pow]
  exact ⟨if_neg (by omega),fun n => by split <;> simp⟩

theorem Edge.minus (u : Edge x) (t : 0 < k) (g : 1 ≤ x.coeff k) :
    Edge (x-(Polynomial.X:Z)^k) := by
  refine ⟨by rw [Polynomial.coeff_sub,u.1,(Edge.power t).1,sub_zero],fun l => ?_⟩
  rw [Polynomial.coeff_sub,Polynomial.coeff_X_pow]
  by_cases e : k=l
  · subst l
    simpa using g
  simpa [e,Ne.symm e] using u.2 l

theorem Edge.cast : Edge x ↔ Positive (series x) := by
  constructor
  · intro z
    refine ⟨fun i h => ?_,fun i => ?_⟩
    · rw [show i=0 by omega,series_coeff,z.1,Int.cast_zero]
    rw [series_coeff]
    exact_mod_cast z.2 _
  intro z
  refine ⟨?_,fun i => ?_⟩
  · have t := z.1 0 (by decide)
    rw [series_coeff] at t
    exact_mod_cast t
  have t := z.2 i
  rw [series_coeff] at t
  exact_mod_cast t

theorem adjacency (P : Matrix (Fin n) (Fin n) Z) :
    castM (1-P)=1-castM P := by
  rw [← cast_one]
  ext i j : 1
  exact map_sub series _ _

theorem legal : Valid (castM P) ↔ ∀ i j, Edge ((1-P) i j) := by
  have e (i j : Fin n) : (1-castM P) i j=series ((1-P) i j) :=
    congrArg (fun A : Matrix (Fin n) (Fin n) S => A i j) (adjacency P).symm
  constructor
  · intro u i j
    rw [Edge.cast,← e]
    exact u.2 i j
  intro u
  refine ⟨Bridge.finite P,fun i j => ?_⟩
  rw [e,← Edge.cast]
  exact u i j

end WilliamsSSE.Paper.Transport
end
