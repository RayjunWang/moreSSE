import Paper.TransportFork

/-! # Merging restores the original on one side and duplicates the arrival column on the other -/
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
variable {A₀ D₀ : Mat n n} {F₀ F₁ F₂ : ℕ → Mat n n}
  {B₀ B₁ B₂ : Matrix (Fin n) (Fin n) Z}

theorem merge_apply (p q i j : Fin n) :
    cm (ints (merge p q)) i j=if i=(if j=q then p else j) then 1 else 0 := by
  simp only [merge,Matrix.of_apply,cm,ints,map_apply]
  split <;> simp

theorem merge_eq (p q : Fin n) :
    cm (ints (merge p q))=1-Matrix.single q q 1+Matrix.single p q 1 := by
  ext i j : 1
  rw [merge_apply,Matrix.add_apply,Matrix.sub_apply,Matrix.one_apply,Matrix.single_apply,
    Matrix.single_apply]
  by_cases t : j=q
  · subst j
    simp [eq_comm]
  simp [t,Ne.symm t]

theorem merge_left (D : Matrix (Fin n) (Fin n) Z) (p q i j : Fin n) :
    (cm (ints (merge p q))*D) i j =
      D i j - (if i=q then D q j else 0) + (if i=p then D q j else 0) := by
  have t (r : Fin n) : (Matrix.single r q (1:Z) * D) i j=if i=r then D q j else 0 := by
    by_cases g : i=r
    · subst i;simp
    rw [Matrix.single_mul_apply_of_ne _ _ _ _ _ g,if_neg g]
  rw [merge_eq,Matrix.add_mul,Matrix.sub_mul,Matrix.one_mul,Matrix.add_apply,
    Matrix.sub_apply,t,t]

theorem fork_first (a : EmptySlot P q) (ne : p ≠ q) :
    1-P = cm (ints (merge p q))*divideAt P p q x := by
  ext i j : 1
  rw [merge_left]
  by_cases y : i=p
  · subst i
    simp only [divideAt,Matrix.of_apply,if_neg ne,if_neg ne.symm,sub_zero,ite_true]
    rw [add_comm,sub_add_cancel]
  by_cases z : i=q
  · subst i
    rw [if_pos rfl,if_neg ne.symm,sub_self,add_zero,(a.out j).1]
  simp only [divideAt,Matrix.of_apply,if_neg y,if_neg z,sub_zero,add_zero]

theorem fork_last :
    1-fork P p q x = divideAt P p q x * cm (ints (merge p q)) := by
  ext i j : 1
  rw [fork,sub_sub_cancel,Matrix.of_apply,Matrix.mul_apply]
  simp only [merge_apply]
  simp

theorem Access.fork (u : Access E a₀ P a) (w : Can P p p x) (z : EmptySlot P q) (ne : p ≠ q) :
    Access E a₀ (Transport.fork P p q x) (Marks.cols a (cm (ints (merge p q)))) :=
  u.exchange (fork_valid u.valid w q) _ (divide_edges u.valid w q) (fork_first z ne) fork_last

end WilliamsSSE.Paper.Transport
end
