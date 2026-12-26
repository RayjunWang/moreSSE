import Paper.TransportSwipe

/-! # A finite run of reroutings realizes the geometric inverse through the prescribed degree -/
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

def param (s : ℕ) (P : Matrix (Fin n) (Fin n) Z) (i p : Fin n) :=
  (1-P) i p * geometric ((1-P) p p) s

theorem param_next (s : ℕ) (ne : i ≠ p) :
    param (s+1) P i p = param s (transvection i p ((1-P) i p)*P) i p + (1-P) i p := by
  have v : (1-transvection i p ((1-P) i p)*P) p p=(1-P) p p := by
    rw [Matrix.sub_apply,transvection_mul_apply_of_ne _ _ _ _ ne.symm,Matrix.sub_apply]
  rw [param,param,step_entry,if_pos rfl,sub_self,zero_add,v,geometric]
  ring

theorem repeated (v : Valid (castM P)) (ne : i ≠ p) (e : Fin n ↪ ℕ) (N s : ℕ) :
    Swipe N e P i p (param s P i p) := by
  induction s generalizing P with
  | zero =>
    rw [param,geometric,mul_zero]
    exact Swipe.zero v ne e N
  | succ s ih =>
    have u : Can P i p ((1-P) i p) := ⟨legal.mp v _ _,by rw [sub_self];exact Edge.zero⟩
    have a := u.swipe v ne e N
    rw [param_next s ne]
    exact a.join (ih a.valid) ne

theorem map_geo (x : Z) (N s : ℕ) :
    reduce N (geometric x s) = geometric (reduce N x) s := by
  induction s with
  | zero => rw [geometric,geometric,map_zero]
  | succ s ih => rw [geometric,geometric,map_add,map_mul,map_one,ih]

theorem param_value (N : ℕ) (ne : i ≠ p) :
    reduce N (param N P i p)= -(reduce N (P i p) * recip (reduce N (P p p))) := by
  rw [param,map_mul,map_geo,Matrix.sub_apply,Matrix.sub_apply,Matrix.one_apply,
    Matrix.one_apply,if_neg ne,if_pos rfl,zero_sub,map_neg,map_sub,map_one,recip]
  ring

end WilliamsSSE.Paper.Transport
end
