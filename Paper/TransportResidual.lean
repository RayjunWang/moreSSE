import Paper.TransportLengths
import Paper.TransportRepeat

/-! # Coefficients remaining after the removal of one shortest loop -/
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
open TriangleSymbol
variable {l₁ l₂ r₁ r₂ : St (RingAt N)} {α β γ : ℕ}
variable {a' b' : (RingAt N)ˣ} {u v' : RingAt N}
open Sorting
variable {d₀ b₁ : ℕ} {g g' : List ℕ}

def rest (N d : ℕ) (x : Z) :=
  (x-(Polynomial.X:Z)^d)*geometric ((Polynomial.X:Z)^d) N

theorem Edge.geo (a : Edge x) (b : Edge y) (N : ℕ) :
    Edge (x*geometric y N) := by
  induction N with
  | zero => rw [geometric,mul_zero];exact Edge.zero
  | succ n ih =>
    rw [geometric,mul_add,mul_one,mul_left_comm]
    exact a.add (b.mul ih)

theorem Edge.rest (a : Edge x) (t : 0 < d) (c : 1 ≤ x.coeff d) (N : ℕ) :
    Edge (Transport.rest N d x) := (a.minus t c).geo (Edge.power t) N

theorem rest_eq (h : 0 < N) (t : 0 < d) (x : Z) :
    1-reduce N x=↑(zeta h d)*(1-reduce N (rest N d x)) := by
  have a : aug h (1-tau N^d)=1 := by simp [aug_zero,zero_pow t.ne']
  have w := reciprocal a
  rw [recip,sub_sub_cancel] at w
  rw [rest,map_mul,map_geo,map_sub,map_pow,zeta_val h t]
  change 1-reduce N x=(1-tau N^d)*(1-(reduce N x-tau N^d)*geometric (tau N^d) N)
  linear_combination (reduce N x-tau N^d)*w

theorem rest_low {j' : ℕ} (a : Edge x) (t : 0 < d) (c : 1 ≤ x.coeff d)
    (h : 0 < N) (v : j' ≤ d) :
    (rest N d x).coeff j' = x.coeff j' - if j'=d then 1 else 0 := by
  obtain ⟨r,rfl⟩ := Nat.exists_eq_succ_of_ne_zero h.ne'
  rw [rest,geometric,mul_add,mul_one,mul_left_comm,Polynomial.coeff_add,
    Polynomial.coeff_sub,Polynomial.coeff_X_pow,Polynomial.coeff_X_pow_mul']
  by_cases b : d ≤ j'
  · rw [if_pos b,Nat.le_antisymm v b,Nat.sub_self]
    have w := (a.rest t c r).1
    unfold rest at w
    rw [w,add_zero]
  rw [if_neg b,add_zero]

end WilliamsSSE.Paper.Transport
end
