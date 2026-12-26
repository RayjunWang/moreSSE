import Paper.TransportValues

/-! # Vertices outside the active part are unchanged at any requested precision -/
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

def Isolated (φ : Z →+* R) (P : Matrix (Fin n) (Fin n) Z) (i : Fin n) :=
  ∀ j, i ≠ j → φ (P i j)=0 ∧ φ (P j i)=0

variable {φ : Z →+* R}

theorem Isolated.swap (c : Isolated φ P i) : Isolated φ Pᵀ i :=
  fun j t => (c j t).symm

theorem Isolated.clear (a : Isolated φ P i) (v : i ≠ p) (w : i ∉ s) (N : ℕ) :
    Isolated φ (Transport.clear N P p s) i := by
  intro j t
  rw [untouched w]
  refine ⟨(a j t).1,?_⟩
  by_cases g : j ∈ s
  · rw [cleared g,map_add,map_mul,(a p v).2,mul_zero,add_zero,(a j t).2]
  rw [untouched g,(a j t).2]

theorem Isolated.separate (a : Isolated φ P i) (v : i ≠ p) (w : i ∉ s) (N : ℕ) :
    Isolated φ (Transport.separate N P p s) i :=
  (((a.clear v w N).swap).clear v w N).swap

theorem outside_diag (u : i ∉ s) : separate N P p s i i=P i i := by
  rw [separate,transpose_apply,untouched u,transpose_apply,untouched u]

def EmptySlot (P : Matrix (Fin n) (Fin n) Z) (i : Fin n) :=
  Isolated (RingHom.id Z) P i ∧ P i i=1

theorem EmptySlot.isolated (a : EmptySlot P i) (φ : Z →+* R) :
    Isolated φ P i := by
  intro j t
  have ⟨x,y⟩ : P i j=0 ∧ P j i=0 := a.1 j t
  change P i j=0 at x
  change P j i=0 at y
  rw [x,y,map_zero]
  exact ⟨rfl,rfl⟩

theorem EmptySlot.separate (a : EmptySlot P i) (t : i ≠ p) (w : i ∉ s) (N : ℕ) :
    EmptySlot (Transport.separate N P p s) i :=
  ⟨a.1.separate t w N,(outside_diag w).trans a.2⟩

theorem isolated_pivot (h : 0 < N) (c : Valid (castM P)) (pn : p ∉ s)
    (v : ∀ i ∉ p::s, Isolated (reduce N) P i) :
    Isolated (reduce N) (separate N P p s) p := by
  intro j t
  by_cases g : j ∈ s
  · exact ⟨separate_row h c pn g,separate_col h c pn g⟩
  have a := v j (by simp [g,t.symm])
  exact ((a.separate t.symm g N) p t.symm).symm

end WilliamsSSE.Paper.Transport
end
