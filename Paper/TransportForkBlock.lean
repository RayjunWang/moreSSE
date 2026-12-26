import Paper.TransportForkStep

/-! # Block of size two produced by the split -/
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

theorem fork_off (a : i ≠ p) (b : i ≠ q) (c : j ≠ q) :
    fork P p q x i j=P i j := by
  rw [fork,Matrix.sub_apply,Matrix.of_apply,divideAt,Matrix.of_apply,if_neg a,
    if_neg b,if_neg c,Matrix.sub_apply,sub_sub_cancel]

theorem fork_block (ne : p ≠ q) :
    fork P p q x p p=1-x ∧ fork P p q x p q= -x ∧
    fork P p q x q p= -((1-P) p p-x) ∧ fork P p q x q q=1-((1-P) p p-x) := by
  simp [fork,divideAt,ne,ne.symm,Matrix.one_apply]

theorem external (ne : p ≠ q) (w : i ≠ p) (t : i ≠ q) :
    fork P p q x i q=P i p ∧ fork P p q x p i=0 ∧ fork P p q x q i=P p i := by
  simp [fork,divideAt,w,t,w.symm,t.symm,ne.symm,Matrix.one_apply]

theorem fork_isolated {φ : Z →+* R} (a : Isolated φ P i) (ne : p ≠ q) (w : i ≠ p) (t : i ≠ q) :
    Isolated φ (fork P p q x) i := by
  intro j d
  by_cases z : j=q
  · subst j
    obtain ⟨u,_,v⟩ := external (P:=P) (x:=x) ne w t
    rw [u,v]
    exact a p w
  rw [fork_off w t z]
  by_cases g : j=p
  · subst j
    rw [(external (P:=P) (x:=x) ne w t).2.1,map_zero]
    exact ⟨(a p w).1,rfl⟩
  rw [fork_off g z t]
  exact a _ d

theorem fork_empty (a : EmptySlot P i) (ne : p ≠ q) (w : i ≠ p) (t : i ≠ q) :
    EmptySlot (fork P p q x) i :=
  ⟨fork_isolated a.1 ne w t,(fork_off w t t).trans a.2⟩

def detach (N : ℕ) (P : Matrix (Fin n) (Fin n) Z) (p q : Fin n) (x : Z) :=
  separate N (fork P p q x) p [q]

theorem detach_off (w : i ≠ p) (t : i ≠ q) : detach N P p q x i i=P i i := by
  rw [detach,outside_diag (by simp [t]),fork_off w t t]

theorem detach_empty (a : EmptySlot P i) (ne : p ≠ q) (w : i ≠ p) (t : i ≠ q) :
    EmptySlot (detach N P p q x) i :=
  (fork_empty a ne w t).separate w (by simp [t]) _

theorem detach_first (ne : p ≠ q) : detach N P p q x p p=1-x := by
  rw [detach,pivot_fixed (by simp [ne])]
  exact (fork_block ne).1

end WilliamsSSE.Paper.Transport
end
