import Paper.TransportMoves

/-! # Simultaneous left and transposed right recollection -/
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

structure Swipe (N : ℕ) (e : Fin n ↪ ℕ) (P : Matrix (Fin n) (Fin n) Z) (i p : Fin n)
    (x : Z) : Prop where
  valid : Valid (castM (transvection i p x*P))
  left : Motion e P (transvection i p x*P) (root (e i) (e p) (reduce N x)) 1
  right : Motion e Pᵀ (transvection i p x*P)ᵀ 1 (root (e p) (e i) (reduce N (-x)))

theorem Swipe.zero (v : Valid (castM P)) (ne : i ≠ p) (e : Fin n ↪ ℕ) (N : ℕ) :
    Swipe N e P i p 0 := by
  constructor
  · simpa using v
  · rw [transvection_zero,Matrix.one_mul,map_zero,rzero (e.injective.ne ne)]
    exact Motion.refl _ _ _
  rw [transvection_zero,Matrix.one_mul,neg_zero,map_zero,rzero (e.injective.ne ne.symm)]
  exact Motion.refl _ _ _

theorem Can.swipe (u : Can P i p x) (v : Valid (castM P)) (ne : i ≠ p)
    (e : Fin n ↪ ℕ) (N : ℕ) : Swipe N e P i p x := by
  refine ⟨(u.routed v ne).1,u.row ne e N,?_⟩
  rw [Matrix.transpose_mul,transvection,Matrix.transpose_add,Matrix.transpose_one,
    Matrix.transpose_single]
  exact u.swap.column ne.symm e N

theorem Swipe.join (a : Swipe N e P i p x) (b : Swipe N e (transvection i p x*P) i p y)
    (ne : i ≠ p) : Swipe N e P i p (y+x) := by
  obtain ⟨z,l,r⟩ := b
  have u := Motion.join a.left l
  have v := Motion.join a.right r
  rw [← Matrix.mul_assoc,transvection_mul_transvection_same _ _ ne] at z u v
  rw [← radd (e.injective.ne ne),← map_add,one_mul] at u
  rw [← radd (e.injective.ne ne.symm),← map_add,← neg_add,one_mul] at v
  exact ⟨z,u,v⟩

end WilliamsSSE.Paper.Transport
end
