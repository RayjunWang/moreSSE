import Paper.TransportRepeat

/-! # Eliminating a column on a given list -/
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
open Scan
variable {s t : List (Fin n)} {f : Vec (RingAt N)}
  {Y₁ Y₂ : Table (RingAt N)}

def clear (N : ℕ) (P : Matrix (Fin n) (Fin n) Z) (p : Fin n) (s : List (Fin n)) :=
  Matrix.of fun i j => if i ∈ s then P i j + param N P i p*P p j else P i j

theorem untouched (u : i ∉ s) (j : Fin n) : clear N P p s i j=P i j := by
  simp [clear,u]

theorem cleared (u : i ∈ s) (j : Fin n) :
    clear N P p s i j=P i j+param N P i p*P p j := by
  simp [clear,u]

theorem clear_empty (N : ℕ) (P : Matrix (Fin n) (Fin n) Z) (p : Fin n) :
    clear N P p [] = P := by ext i j : 1;simp [clear]

theorem clear_next (ne : i ≠ p) (w : i ∉ s) :
    clear N P p (i::s)=clear N (transvection i p (param N P i p)*P) p s := by
  ext j t : 1
  by_cases a : j=i
  · subst j
    rw [cleared (by simp),untouched w,transvection_mul_apply_same]
  simp only [clear,Matrix.of_apply,List.mem_cons,a,false_or,param,Matrix.sub_apply,
    transvection_mul_apply_of_ne _ _ _ _ a,transvection_mul_apply_of_ne _ _ _ _ ne.symm]

theorem clear_mod (u : i ∈ s) (ne : i ≠ p) (j : Fin n) :
    reduce N (clear N P p s i j)=reduce N (P i j)-
      reduce N (P i p)*recip (reduce N (P p p))*reduce N (P p j) := by
  rw [cleared u,map_add,map_mul,param_value N ne]
  ring

end WilliamsSSE.Paper.Transport
end
