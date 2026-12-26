import Paper.TransportOutput

/-! # Identical low matrices at the assigned final vertices -/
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

def ordered (G₀ : List (List ℕ)) := G₀.flatten.insertionSort leLength

def target (n : ℕ) (l : List ℕ) := (front n l.length).zip l

theorem target_fst (a : g.length ≤ n) : (target n g).map Prod.fst=front n g.length :=
  List.map_fst_zip (total_front a).le

theorem slots_zip (e : Fin n ↪ ℕ) (s : List (Fin n)) (l : List ℕ) :
    slots e (s.zip l)=(s.map e).zip l := by
  induction s generalizing l with
  | nil => rfl
  | cons i s ih =>
    cases l with
    | nil => simp [slots]
    | cons x l =>
      change (e i,x)::slots e (s.zip l)=(e i,x)::(s.map e).zip l
      rw [ih]

theorem Allocated.final (a : Allocated e G₀ rs) :
    (slots e (assigned rs)).insertionSort byLength=slots e (target n (ordered G₀)) := by
  rw [a.order,target,ordered,List.length_insertionSort,slots_zip]

theorem slots_mem (i : Fin n) (d : ℕ) :
    (e i,d) ∈ slots e xs ↔ (i,d) ∈ xs := by
  rw [slots,List.mem_map]
  constructor
  · rintro ⟨⟨j,k⟩,a,b⟩
    obtain ⟨g,w⟩ := Prod.mk.inj b
    rwa [← e.injective g,← w]
  exact fun t => ⟨_,t,rfl⟩

theorem Output.replace (z : Output h P xs) (u : ∀ i d, (i,d) ∈ xs ↔ (i,d) ∈ ys) :
    Output h P ys := by
  refine ⟨z.toQuiet,?_,?_⟩
  · rintro ⟨i,d⟩ t
    exact z.known _ ((u i d).mpr t)
  intro i t
  apply z.unused
  intro v
  obtain ⟨⟨j,d⟩,l,rfl⟩ := List.mem_map.mp v
  exact t (List.mem_map.mpr ⟨_,(u j d).mp l,rfl⟩)

theorem Output.arranged (z : Output h P (assigned rs)) (a : Allocated e G₀ rs) :
    Output h P (target n (ordered G₀)) := by
  apply z.replace
  intro i d
  rw [← slots_mem (e:=e),← slots_mem (e:=e) (xs:=target _ _),← a.final]
  exact (List.perm_insertionSort ..).mem_iff.symm

theorem Output.unique (a : Output h P xs) (b : Output h Q xs) :
    (reduce N).mapMatrix P=(reduce N).mapMatrix Q := by
  ext i j
  change reduce N (P i j)=reduce N (Q i j)
  by_cases y : i=j
  · subst j
    by_cases t : i ∈ xs.map Prod.fst
    · obtain ⟨r,w,rfl⟩ := List.mem_map.mp t
      exact (a.known _ w).trans (b.known _ w).symm
    rw [a.unused _ t,b.unused _ t]
  rw [(a.all i j y).1,(b.all i j y).1]

end WilliamsSSE.Paper.Transport
end
