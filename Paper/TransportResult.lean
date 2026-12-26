import Paper.TransportCounts

/-! # A comparison of two positive normalizations with a signed word -/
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

variable {r : ℕ}

structure Finish (h : 0 < N) (e : Fin n ↪ ℕ) (r : ℕ) (s : m ≤ n)
    (E : Mat m m) (u : Fin m → M) (P : Matrix (Fin n) (Fin n) Z)
    (a : Fin n → M) (z : SG.Vector N) : Prop where
  access : Access E u P a
  arrow : Nonempty (Arrow h e (present (position s) (ints E)) P (names (position s) u)
    a (norm N r e (position s) (ints E)) (chart N r e P) z)

theorem compare (p : Path h M (ints E) (ints J) a₀ b₀ v w)
    {s : m ≤ n} {t : d ≤ n} (x : Finish h e r s E a₀ P a z)
    (y : Finish h e r t J b₀ Q b z')
    (f : Nonempty (Arrow h e (present (position s) (ints E)) (present (position t) (ints J))
      (names (position s) a₀) (names (position t) b₀)
      (norm N r e (position s) (ints E)) (norm N r e (position t) (ints J)) v))
    (u : N < K) (g : (reduce (K+K)).mapMatrix P=(reduce (K+K)).mapMatrix Q)
    (kn : r ∉ List.ofFn e) (l : 4 ≤ n) :
    -z+v+z'-w ∈ SG.group E N := by
  obtain ⟨i⟩ := x.arrow
  obtain ⟨j⟩ := y.arrow
  obtain ⟨q⟩ := f
  have c := ((i.inv.join q).join j).observed u kn (by simpa using l)
    x.access.aug y.access.aug x.access.model y.access.model g
  rw [← p.sg]
  exact x.access.difference y.access (equal_groups p.models.1 p.models.2 N) c

end WilliamsSSE.Paper.Transport
end
