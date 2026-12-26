import Paper.TransportCut

/-! # The full sequence of pivots leaves precisely the reversed diagonal word -/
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

def pivots (N k : ℕ) (e : Fin n ↪ ℕ) (P : Matrix (Fin n) (Fin n) Z)
    (s : List (Fin n)) :=
  (s.reverse.map (pivot N k e P)).prod

def diag (N : ℕ) : List (Fin n) → Matrix (Fin n) (Fin n) Z → Matrix (Fin n) (Fin n) Z
  | [], P => P
  | p::s, P => diag N s (separate N P p s)

theorem diag_outside (w : i ∉ s) :
    Transport.diag N s P i i=P i i := by
  induction s generalizing P with
  | nil => rfl
  | cons p s ih =>
    rw [List.mem_cons,not_or] at w
    rw [Transport.diag,ih w.2,outside_diag w.2]

theorem diag_isolated {φ : Z →+* R} (a : Isolated φ P i) (w : i ∉ s) :
    Isolated φ (Transport.diag N s P) i := by
  induction s generalizing P with
  | nil => exact a
  | cons p s ih =>
    rw [List.mem_cons,not_or] at w
    exact ih (a.separate w.1 w.2 N) w.2

theorem diag_empty (a : EmptySlot P i) (w : i ∉ s) : EmptySlot (Transport.diag N s P) i :=
  ⟨diag_isolated a.1 w,(diag_outside w).trans a.2⟩

theorem diag_result (h : 0 < N) (c : Valid (castM P)) (nd : s.Nodup)
    (off : ∀ i ∉ s, Isolated (reduce N) P i) (e : Fin n ↪ ℕ) (kn : k ∉ s.map e) :
    Valid (castM (Transport.diag N s P)) ∧
    (∀ i, Isolated (reduce N) (Transport.diag N s P) i) ∧
    Pass e s P (Transport.diag N s P) (normal N k e s P)
      (pivots N k e (Transport.diag N s P) s) := by
  induction s generalizing P with
  | nil =>
    simp only [Transport.diag,normal,List.map_nil,SchurLift.lift,pivots,List.reverse_nil,List.prod_nil]
    exact ⟨c,fun i => off i (by simp),Pass.refl _ _ _ _⟩
  | cons p s ih =>
    rw [List.nodup_cons] at nd
    rw [List.map_cons,List.mem_cons,not_or] at kn
    obtain ⟨t,g⟩ := normal_step c h e k nd.1 nd.2
    have d (i : Fin n) (w : i ∉ s) : Isolated (reduce N) (separate N P p s) i := by
      by_cases r : i=p
      · subst i
        exact isolated_pivot h c nd.1 off
      exact (off i (by simp [r,w])).separate r w N
    obtain ⟨a,b,f⟩ := ih t nd.2 d kn.2
    refine ⟨a,b,g.join ?_⟩
    have np : e p ∉ s.map e := by simpa [e.injective.eq_iff] using nd.1
    have j (r : St (RingAt N)) (v : Inside e s r) : Commute (pivot N k e P p) r :=
      v.diagonal (Ne.symm kn.1) np kn.2 _ _
    have z := (f.append j).mono (List.subset_cons_of_subset p (List.Subset.refl s))
    have y : pivot N k e (Transport.diag N (p::s) P) p=pivot N k e P p := by
      rw [pivot,pivot,Transport.diag,diag_outside nd.1,pivot_fixed nd.1]
    rw [pivots,List.reverse_cons,List.map_append,List.prod_append,List.map_singleton,
      List.prod_singleton,y]
    exact z

end WilliamsSSE.Paper.Transport
end
