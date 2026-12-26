import Paper.TransportLanes

/-! # Independent blocks can be processed in succession -/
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

theorem outside_starts (w : spare k e) (d : s.Disjoint (members rs))
    (a : Inside e s U) : Commute (starts N k e P rs) U := by
  induction rs with
  | nil => exact Commute.one_left _
  | cons r rs ih =>
    rw [members_cons,List.disjoint_append_right] at d
    rw [starts_cons]
    exact (a.diagonal (w (beginAt r)) (mapped_not_mem _ (fun b => d.1 b (begin_mem r)))
      (w.off _) _ _).mul_left (ih d.2)

theorem outside_terms (w : spare k e) (d : ∀ x ∈ xs, x.1 ∉ s)
    (a : Inside e s U) : Commute (terms h e k xs) U := by
  induction xs with
  | nil => exact Commute.one_left _
  | cons x xs ih =>
    obtain ⟨p,i⟩ := x
    rw [terms_cons]
    exact (a.diagonal (w p) (mapped_not_mem _ (d (p,i) (by simp)))
      (w.off _) _ _).mul_left (ih (fun j u => d _ (by simp [u])))

theorem combine_blocks (w : spare k e) (d : (indices r).Disjoint (members rs))
    (y : Leaves P Q (indices r))
    (a : Pass e (indices r) P Q (pivot N k e P (beginAt r)) (terms h e k r.1))
    (b : Pass e (members rs) Q D (starts N k e Q rs) (terms h e k (assigned rs))) :
    Pass e (members (r::rs)) P D (starts N k e P (r::rs)) (terms h e k (assigned (r::rs))) := by
  have j (x : Fin n × ℕ) (u : x ∈ r.1) : x.1 ∉ members rs := d (loop_in (r:=r) u)
  have x : indices r ⊆ members (r::rs) := fun _ u => used_mem (by simp) u
  have z : members rs ⊆ members (r::rs) := by
    rw [members_cons];exact List.subset_append_right _ _
  rw [members_cons] at x z
  rw [starts_outside d y] at b
  rw [starts_cons,assigned_cons,terms_append,members_cons]
  exact ((a.append (fun _ => outside_starts w d)).mono x).join
    ((b.prepend (fun _ => outside_terms w j)).mono z)

end WilliamsSSE.Paper.Transport
end
