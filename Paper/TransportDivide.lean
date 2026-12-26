import Paper.TransportLanes

/-! # Cutting the assigned list into blocks and appending the terminal names -/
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

def patternOf (rs : List (Lane n)) := rs.map (fun r => r.1.map Prod.snd)
def terminals (rs : List (Lane n)) := rs.map Prod.snd

theorem divide_names (G₀ : List (List ℕ)) (t : List (Fin n)) (xs : List (Fin n × ℕ))
    (h : xs.map Prod.snd=G₀.flatten) (t₀ : t.length=G₀.length) :
    ∃ rs : List (Lane n), patternOf rs=G₀ ∧ assigned rs=xs ∧ terminals rs=t := by
  induction G₀ generalizing t xs with
  | nil =>
    have u : t=[] := by simpa using t₀
    have v : xs=[] := by simpa using h
    exact ⟨[],rfl,v.symm,u.symm⟩
  | cons g gs ih =>
    obtain _|⟨i,t⟩ := t
    · simp at t₀
    rw [List.length_cons,List.length_cons,Nat.add_right_cancel_iff] at t₀
    rw [List.flatten_cons] at h
    have x : (xs.take g.length).map Prod.snd=g := by rw [List.map_take,h,List.take_left]
    have y : (xs.drop g.length).map Prod.snd=gs.flatten := by rw [List.map_drop,h,List.drop_left]
    obtain ⟨rs,z,u,v⟩ := ih t _ y t₀
    refine ⟨(xs.take g.length,i)::rs,?_,?_,?_⟩
    · exact congr (congrArg List.cons x) z
    · rw [assigned_cons,u,List.take_append_drop]
    exact congrArg (List.cons i) v

theorem all_members (rs : List (Lane n)) :
    (members rs).Perm ((assigned rs).map Prod.fst ++ terminals rs) := by
  induction rs with
  | nil => exact .refl _
  | cons r rs ih =>
    rw [members_cons,assigned_cons,List.map_append,indices,deck,List.append_assoc,
      List.singleton_append,List.append_assoc]
    apply List.Perm.append_left
    exact (ih.cons _).trans List.perm_middle.symm

theorem listed (rs : List (Lane n)) :
    (assigned rs).map Prod.snd = (patternOf rs).flatten := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    rw [assigned_cons,List.map_append,ih]
    rfl

theorem starts_part (rs : List (Lane n)) : (rs.map beginAt).Sublist (members rs) := by
  induction rs with
  | nil => exact .slnil
  | cons r rs ih =>
    rw [members_cons,List.map_cons]
    exact (List.singleton_sublist.mpr (begin_mem r)).append ih

end WilliamsSSE.Paper.Transport
end
