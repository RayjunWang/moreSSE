import Paper.TransportLanes

/-! # Assigning the final names backwards through a stable sort -/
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

abbrev leLength (a b : ℕ) := a ≤ b

theorem pull_insert (e : Fin n ↪ ℕ) (d : ℕ) (r₀ : List ℕ) (s : List (Fin n))
    (a : s.length=r₀.length+1) :
    ∃ i t, (i::t).Perm s ∧ t.length=r₀.length ∧
      List.orderedInsert byLength (e i,d) ((t.map e).zip r₀) =
      (s.map e).zip (List.orderedInsert leLength d r₀) := by
  induction r₀ generalizing s with
  | nil =>
    obtain _|⟨i,t⟩ := s
    · simp at a
    have u : t=[] := by simpa using a
    subst t
    exact ⟨i,[],List.Perm.refl _,rfl,by simp⟩
  | cons x r₀ ih =>
    obtain _|⟨i,t⟩ := s
    · simp at a
    rw [List.length_cons,List.length_cons,Nat.add_right_cancel_iff] at a
    obtain _|⟨j,v⟩ := t
    · simp at a
    by_cases w : d ≤ x
    · exact ⟨i,_,List.Perm.refl _,a,by simp [List.orderedInsert,byLength,leLength,w]⟩
    obtain ⟨p,l,b,c,g⟩ := ih (j::v) a
    refine ⟨p,i::l,(List.Perm.swap _ _ _).trans (b.cons i),by simp [c],?_⟩
    simp only [List.map_cons,List.zip_cons_cons,List.orderedInsert,byLength,leLength,
      if_neg w,List.cons.injEq,true_and]
    exact g

theorem pull_sort (e : Fin n ↪ ℕ) (r₀ : List ℕ) (s : List (Fin n))
    (a : s.length=r₀.length) :
    ∃ xs : List (Fin n × ℕ), xs.map Prod.snd=r₀ ∧ (xs.map Prod.fst).Perm s ∧
      (slots e xs).insertionSort byLength = (s.map e).zip (r₀.insertionSort leLength) := by
  induction r₀ generalizing s with
  | nil =>
    have u : s=[] := by simpa using a
    subst s
    exact ⟨[],rfl,List.Perm.refl _,rfl⟩
  | cons i r₀ ih =>
    obtain ⟨p,t,b,z,g⟩ := pull_insert e i (r₀.insertionSort leLength) s (by simpa using a)
    rw [List.length_insertionSort] at z
    obtain ⟨xs,u,l,w⟩ := ih t z
    refine ⟨(p,i)::xs,by rw [List.map_cons,u],(l.cons p).trans b,?_⟩
    change List.insertionSort byLength ((e p,i)::slots e xs)=_
    rw [List.insertionSort_cons,w,g,List.insertionSort_cons]

end WilliamsSSE.Paper.Transport
end
