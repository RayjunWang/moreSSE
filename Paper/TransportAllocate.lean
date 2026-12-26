import Paper.TransportInsert
import Paper.TransportDivide

/-! # Common target positions independent of the original list of pivots -/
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
variable {xs ys : List (Fin n × ℕ)} {b₀' : Fin n}
variable {r : Lane n} {rs rt : List (Lane n)}
variable {r₀ : List ℕ} {G₀ : List (List ℕ)}

def front (n d : ℕ) := ((List.finRange n).take d).reverse
def below (n d m : ℕ) := ((List.finRange n).drop d).take m

theorem total_front (w : d ≤ n) : (front n d).length=d := by
  simp [front,Nat.min_eq_left w]

theorem front_bound (w : i ∈ front n d) : i.val < d := by
  rw [front,List.mem_reverse,List.mem_take_iff_getElem] at w
  obtain ⟨j,t,rfl⟩ := w
  rw [List.getElem_finRange]
  exact (lt_min_iff.mp t).1

theorem below_bound (w : i ∈ below n d m) : i.val < d+m := by
  rw [below,List.mem_take_iff_getElem] at w
  obtain ⟨j,t,rfl⟩ := w
  rw [List.getElem_drop,List.getElem_finRange]
  exact Nat.add_lt_add_left (lt_min_iff.mp t).1 d

theorem front_below (d m n : ℕ) : (front n d ++ below n d m).Nodup := by
  have a := List.nodup_finRange n
  have g : (((List.finRange n).take d)++(List.finRange n).drop d).Nodup :=
    by rw [List.take_append_drop];exact a
  rw [List.nodup_append'] at g
  refine List.nodup_append'.mpr ⟨List.nodup_reverse.mpr g.1,g.2.1.take,?_⟩
  intro i b t
  exact g.2.2 (List.mem_reverse.mp b) (List.mem_of_mem_take t)

structure Allocated (e : Fin n ↪ ℕ) (G₀ : List (List ℕ)) (rs : List (Lane n)) : Prop where
  nd : (members rs).Nodup
  small : ∀ i ∈ members rs, i.val < G₀.flatten.length+G₀.length
  pattern : patternOf rs=G₀
  order : (slots e (assigned rs)).insertionSort byLength =
    ((front n G₀.flatten.length).map e).zip (G₀.flatten.insertionSort leLength)

theorem allocate (e : Fin n ↪ ℕ) (G₀ : List (List ℕ))
    (w : G₀.flatten.length+G₀.length ≤ n) : ∃ rs, Allocated e G₀ rs := by
  let d := G₀.flatten.length
  let m := G₀.length
  obtain ⟨xs,t,j,k⟩ := pull_sort e G₀.flatten (front n d) (total_front (by unfold d;omega))
  have z : (below n d m).length=G₀.length := by
    rw [below,List.length_take,List.length_drop,List.length_finRange]
    exact Nat.min_eq_left (by unfold d m;omega)
  obtain ⟨rs,p,q,s⟩ := divide_names G₀ _ xs t z
  have a := all_members rs
  rw [q,s] at a
  have b := a.trans (j.append_right (below n d m))
  refine ⟨rs,b.nodup_iff.mpr (front_below _ _ _),?_,p,by rw [q];exact k⟩
  intro i u
  rcases List.mem_append.mp (b.mem_iff.mp u) with f|g
  · exact (front_bound f).trans_le (Nat.le_add_right _ _)
  exact below_bound g

end WilliamsSSE.Paper.Transport
end
