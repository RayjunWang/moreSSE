import Paper.TransportAllocate

/-! # The embedding prescribed by a list of allocated blocks -/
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

def shapes (f : Fin m → List ℕ) := (List.ofFn f).reverse

theorem shape_count (f : Fin m → List ℕ) : (shapes f).length=m := by simp [shapes]

theorem unique_begin (nd : (members rs).Nodup) (r₁ r₂ : Lane n)
    (w : r₁ ∈ rs) (u : r₂ ∈ rs) (t : beginAt r₂ ∈ indices r₁) :
    r₁=r₂ := by
  induction rs with
  | nil => exact (List.not_mem_nil w).elim
  | cons r rs ih =>
    rw [members_cons,List.nodup_append'] at nd
    rcases List.mem_cons.mp w with rfl|w₁ <;> rcases List.mem_cons.mp u with rfl|u₁
    · rfl
    · exact (nd.2.2 t (member_in u₁)).elim
    · exact (nd.2.2 (begin_mem _) (used_mem w₁ t)).elim
    exact ih nd.2.1 w₁ u₁

theorem realize_list {α : Type} (l : List α) (h : l.length=m) :
    ∃ f : Fin m → α, List.ofFn f=l := by subst m;exact ⟨_,List.ofFn_get l⟩

structure Origin (X : Fin m ↪ Fin n) (f : Fin m → List ℕ) (rs : List (Lane n)) : Prop where
  heads : (List.ofFn X).reverse = rs.map beginAt
  correspond : ∀ r ∈ rs, ∃ i, beginAt r=X i ∧ r.1.map Prod.snd=f i

theorem Allocated.origin {f : Fin m → List ℕ} (a : Allocated e (shapes f) rs) :
    ∃ X, Origin X f rs := by
  have len : rs.reverse.length=m := by
    have v := shape_count f
    rw [← a.pattern,patternOf,List.length_map] at v
    rw [List.length_reverse,v]
  obtain ⟨g,y⟩ := realize_list _ len
  have z : List.ofFn (beginAt ∘ g)=(rs.map beginAt).reverse := by
    rw [← List.map_ofFn,y,List.map_reverse]
  have t := (starts_part rs).nodup a.nd
  let X : Fin m ↪ Fin n := ⟨beginAt ∘ g,List.nodup_ofFn.mp (z.symm ▸ List.nodup_reverse.mpr t)⟩
  have p : (fun i => (g i).1.map Prod.snd)=f := by
    apply List.ofFn_injective
    change List.ofFn ((fun r : Lane n => r.1.map Prod.snd) ∘ g)=_
    rw [← List.map_ofFn,y,List.map_reverse]
    change (patternOf rs).reverse=_
    rw [a.pattern,shapes,List.reverse_reverse]
  refine ⟨X,by change (List.ofFn (beginAt ∘ g)).reverse=_;rw [z,List.reverse_reverse],?_⟩
  intro r u
  have d : r ∈ List.ofFn g := by rw [y,List.mem_reverse];exact u
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp d
  exact ⟨i,rfl,congrFun p i⟩

end WilliamsSSE.Paper.Transport
end
