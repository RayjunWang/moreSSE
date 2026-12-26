import Paper.TransportSeparate

/-! # Values remaining after a pivot, in the full truncation -/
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

theorem vanish_at (h : 0 < N) (c : Valid (castM P)) (pn : p ∉ s) (u : i ∈ s) :
    reduce N (clear N P p s i p)=0 := by
  have ne : i ≠ p := fun w => pn (w ▸ u)
  have a := reciprocal (pivot_aug h c p)
  rw [clear_mod u ne,mul_assoc,mul_comm (recip _),a,mul_one,sub_self]

theorem separate_col (h : 0 < N) (c : Valid (castM P)) (pn : p ∉ s) (u : i ∈ s) :
    reduce N (separate N P p s i p)=0 := by
  rw [separate,transpose_apply,untouched pn,transpose_apply,vanish_at h c pn u]

theorem separate_row (h : 0 < N) (c : Valid (castM P)) (pn : p ∉ s) (u : i ∈ s) :
    reduce N (separate N P p s p i)=0 := by
  have ne : i ≠ p := fun w => pn (w ▸ u)
  have a := reciprocal (pivot_aug h c p)
  rw [separate,transpose_apply,clear_mod u ne,transpose_apply,transpose_apply,
    untouched pn,untouched pn,mul_assoc,mul_comm (recip _),a,mul_one,sub_self]

theorem separate_inner (h : 0 < N) (c : Valid (castM P)) (pn : p ∉ s)
    (u : i ∈ s) (w : j ∈ s) :
    reduce N (separate N P p s i j)=reduce N (P i j)-
      reduce N (P i p)*recip (reduce N (P p p))*reduce N (P p j) := by
  have ip : i ≠ p := fun y => pn (y ▸ u)
  have jp : j ≠ p := fun y => pn (y ▸ w)
  rw [separate,transpose_apply,clear_mod w jp,transpose_apply,transpose_apply,transpose_apply,
    transpose_apply,vanish_at h c pn u,mul_zero,sub_zero,clear_mod u ip]

end WilliamsSSE.Paper.Transport
end
