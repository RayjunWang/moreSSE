import Paper.TransportFormula

/-! # Independence of the low Schur pivots from the working precision -/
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
variable {recipe : Fin m → List ℕ}
variable {other : Fin d → List ℕ} {uK : 0 < K}

theorem schur_precision (h : 0 < N) (u : N ≤ K) (c : Valid (castM P)) (d : Valid (castM Q))
    (pn : p ∉ s) (g : ∀ i ∈ p::s, ∀ j ∈ p::s, reduce N (P i j) = reduce N (Q i j))
    (a : i ∈ s) (b : j ∈ s) :
    reduce N (separate K P p s i j) = reduce N (separate N Q p s i j) := by
  have k := h.trans_le u
  have e := g p (by simp) p (by simp)
  have w := congrArg (downgrade u) (reciprocal (pivot_aug k c p))
  rw [map_mul,downgrade_reduce,e,map_one] at w
  have z : downgrade u (recip (reduce K (P p p)))=recip (reduce N (Q p p)) := by
    rw [← one_mul (downgrade u _),← reciprocal (pivot_aug h d p)]
    calc
      _ = recip (reduce N (Q p p))*(reduce N (Q p p)*downgrade u (recip (reduce K (P p p)))) := by ring
      _ = _ := by rw [w,mul_one]
  rw [← downgrade_reduce u,separate_inner k c pn a b,separate_inner h d pn a b,
    map_sub,map_mul,map_mul,z,downgrade_reduce,downgrade_reduce,downgrade_reduce,
    g i (by simp [a]) j (by simp [b]),g i (by simp [a]) p (by simp),
    g p (by simp) j (by simp [b])]

theorem diag_precision (h : 0 < N) (u : N ≤ K) (c : Valid (castM P)) (d : Valid (castM Q))
    (nd : s.Nodup) (g : ∀ i ∈ s, ∀ j ∈ s, reduce N (P i j) = reduce N (Q i j))
    (a : i ∈ s) : reduce N (Transport.diag K s P i i)=reduce N (Transport.diag N s Q i i) := by
  induction s generalizing P Q with
  | nil => simp at a
  | cons p s ih =>
    obtain ⟨pn,nd⟩ := List.nodup_cons.mp nd
    rw [Transport.diag,Transport.diag]
    rcases List.mem_cons.mp a with rfl|a
    · rw [diag_outside pn,diag_outside pn,pivot_fixed pn,pivot_fixed pn]
      exact g _ (by simp) _ (by simp)
    let e : Fin n ↪ ℕ := ⟨Fin.val,Fin.val_injective⟩
    exact ih (normal_step c (h.trans_le u) e n pn nd).1 (normal_step d h e n pn nd).1
      nd (fun _ x _ y => schur_precision h u c d pn g x y) a

theorem resolved_precision (h : 0 < N) (u : N ≤ K) (E : Mat m m) (i : Fin m) :
    reduce N (resolved K (ints E) i i)=reduce N (resolved N (ints E) i i) :=
  diag_precision h u (legal_linear E) (legal_linear E) (List.nodup_finRange _)
    (fun _ _ _ _ => rfl) (List.mem_finRange i)

end WilliamsSSE.Paper.Transport
end
