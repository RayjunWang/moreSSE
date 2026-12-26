import Paper.TransportHead

/-! # Extracting all the loops belonging to one pivot -/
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

theorem extract_one (v : Quiet h P) (w : spare k e) (nd : (deck xs i).Nodup)
    (vac : ∀ j ∈ deck xs i, j ≠ firstAt xs i → EmptySlot P j)
    (r : Lengths h d₀ (reduce N (P (firstAt xs i) (firstAt xs i))) (xs.map Prod.snd)) :
    ∃ Q, Quiet h Q ∧ Leaves P Q (deck xs i) ∧ Given h Q xs ∧ reduce N (Q i i)=1 ∧
      Pass e (deck xs i) P Q (pivot N k e P (firstAt xs i)) (terms h e k xs) := by
  induction xs generalizing P d₀ with
  | nil =>
    obtain ⟨t,g⟩ := empty_start v w r
    refine ⟨_,v,Leaves.refl _ _,fun _ z => (List.not_mem_nil z).elim,t,?_⟩
    rw [terms_nil,g]
    exact Pass.refl _ _ _ _
  | cons z xs ih =>
    obtain ⟨p,d⟩ := z
    let q := firstAt xs i
    have u : q ∈ deck xs i := first_mem _ _
    change (p::deck xs i).Nodup at nd
    rw [List.nodup_cons] at nd
    have pq : p ≠ q := fun g => nd.1 (g.symm ▸ u)
    change Lengths h d₀ (reduce N (P p p)) (d::xs.map Prod.snd) at r
    have old (j : Fin n) (b : j ∈ deck xs i) : EmptySlot P j :=
      vac j (List.mem_cons_of_mem _ b) (fun g : j=p => nd.1 (g ▸ b))
    obtain ⟨a,t,g,l⟩ := schedule_step v w (old q u) pq r
    have y := Leaves.detach (P:=P) (N:=N) (x:=(Polynomial.X:Z)^d) pq
    have z₀ (j : Fin n) (b : j ∈ deck xs i) (f : j ≠ q) :
        EmptySlot (takeLoop N P p q d) j := by
      have jp : j ≠ p := fun h => nd.1 (h ▸ b)
      exact y.unused j (by simp [jp,f]) (old j b)
    obtain ⟨Q,v',R',s',c',r'⟩ := ih a nd.2 z₀ g
    have sub : [p,q] ⊆ p::deck xs i := by simp [List.cons_subset,u]
    have sub' : deck xs i ⊆ p::deck xs i := List.subset_cons_of_subset _ (List.Subset.refl _)
    refine ⟨Q,v',(y.mono sub).join (R'.mono sub'),?_,c',?_⟩
    · intro a z
      rcases List.mem_cons.mp z with rfl|z
      · change reduce N (Q p p)=_
        rw [R'.same _ nd.1,t]
      exact s' a z
    have m (z : St (RingAt N)) (f : Inside e (deck xs i) z) :
        Commute (tor (e p) k (zeta h d)) z :=
      f.diagonal (w p) (mapped_not_mem _ nd.1) (w.off _) _ _
    rw [terms_cons]
    exact (l.mono sub).join ((r'.prepend m).mono sub')

end WilliamsSSE.Paper.Transport
end
