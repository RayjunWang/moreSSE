import Paper.TransportClear

/-! # The exact Schur clearing, first a column and then a row -/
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

def separate (N : ℕ) (P : Matrix (Fin n) (Fin n) Z) (p : Fin n) (s : List (Fin n)) :=
  (clear N (clear N P p s)ᵀ p s)ᵀ

theorem separation (c : Valid (castM P)) (pn : p ∉ s) (nd : s.Nodup)
    {g : Vec (RingAt N)}
    (u : ∀ i ∈ s, f (e i)=reduce N (P i p)*recip (reduce N (P p p)))
    (w : ∀ j ∈ s, g (e j)=reduce N (P p j)*recip (reduce N (P p p))) :
    Valid (castM (separate N P p s)) ∧
    Motion e P (separate N P p s) ((family _).col (e p) f (s.map e))⁻¹
      ((family _).row (e p) g (s.map e)) := by
  obtain ⟨d,l,_⟩ := clear_pair c pn nd u
  have v : Valid (castM (clear N P p s)ᵀ) := valid_swap d
  have q : ∀ j ∈ s, g (e j)=reduce N ((clear N P p s)ᵀ j p)*recip (reduce N ((clear N P p s)ᵀ p p)) := by
    intro j t
    rw [transpose_apply,transpose_apply,untouched pn,untouched pn,w j t]
  obtain ⟨z,_,r⟩ := clear_pair v pn nd q
  rw [Matrix.transpose_transpose] at r
  have y := l.join r
  rw [one_mul,mul_one] at y
  exact ⟨valid_swap z,y⟩

theorem pivot_fixed (u : p ∉ s) : separate N P p s p p=P p p := by
  rw [separate,transpose_apply,untouched u,transpose_apply,untouched u]

theorem pivot_aug (h : 0 < N) (c : Valid (castM P)) (p : Fin n) :
    aug h (reduce N (P p p))=1 := by
  rw [aug_reduce,← Polynomial.coeff_zero_eq_eval_zero]
  have z : Elementary.layer P 0=1 := augmentation c
  change Elementary.layer P 0 p p=1
  rw [z,Matrix.one_apply,if_pos rfl]

end WilliamsSSE.Paper.Transport
end
