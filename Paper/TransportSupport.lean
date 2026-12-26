import Paper.TransportOutside

/-! # Local word actions commute with torus factors on the remaining vertices -/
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

def Inside (e : Fin n ↪ ℕ) (s : List (Fin n)) (U : St R) :=
  ∀ (i j : ℕ), i ≠ j → i ∉ s.map e → j ∉ s.map e → ∀ x, Commute (root i j x) U

namespace Inside
variable {u v : St R}

theorem one (e : Fin n ↪ ℕ) (s : List (Fin n)) : Inside e s (1:St R) :=
  fun _ _ _ _ _ _ => Commute.one_right _

theorem mul (a : Inside e s u) (b : Inside e s v) : Inside e s (u*v) :=
  fun i j r x y z => (a i j r x y z).mul_right (b i j r x y z)

theorem inv (a : Inside e s u) : Inside e s u⁻¹ :=
  fun i j r x y z => (a i j r x y z).inv_right

theorem mono (a : Inside e s u) (b : s ⊆ t) : Inside e t u :=
  fun i j r x y z => a i j r (fun d => x (List.map_subset _ b d))
    (fun d => y (List.map_subset _ b d)) z

theorem elem (e : Fin n ↪ ℕ) (a : i ∈ s) (b : j ∈ s) (w : i ≠ j) (x : R) :
    Inside e s (root (e i) (e j) x) := by
  intro k l kl r z y
  have u : k ≠ e j := fun d => r (List.mem_map.mpr ⟨_,b,d.symm⟩)
  have v : e i ≠ l := fun d => z (List.mem_map.mpr ⟨_,a,d⟩)
  exact (family _).apart kl (e.injective.ne w) u v.symm y x

theorem diagonal (a : Inside e s u) (w : α ≠ β)
    (l : α ∉ s.map e) (r : β ∉ s.map e) (x y : R) :
    Commute (H α β x y) u := by
  have f (z t : R) : Commute (swap α β z t) u :=
    ((a _ _ w l r z).mul_left (a _ _ w.symm r l (-t))).mul_left (a _ _ w l r z)
  exact (f _ _).mul_left (f _ _)

theorem column (e : Fin n ↪ ℕ) (pn : p ∉ s) (f : Vec R) :
    Inside e (p::s) ((family _).col (e p) f (s.map e)) := by
  intro i j w l r x
  apply Roots.col_comm
  intro k t
  obtain ⟨a,u,rfl⟩ := List.mem_map.mp t
  exact elem (i:=a) (j:=p) e (List.mem_cons_of_mem _ u) (List.mem_cons_self) (fun d => pn (d ▸ u))
    (f (e a)) _ _ w l r x

theorem row (e : Fin n ↪ ℕ) (pn : p ∉ s) (f : Vec R) :
    Inside e (p::s) ((family _).row (e p) f (s.map e)) := by
  intro i j w l r x
  apply Commute.inv_right
  apply Roots.col_comm
  intro k t
  obtain ⟨a,u,rfl⟩ := List.mem_map.mp t
  exact elem (i:=p) (j:=a) e (List.mem_cons_self) (List.mem_cons_of_mem _ u) (fun d => pn (d.symm ▸ u))
    (-f (e a)) _ _ w l r x

end Inside

end WilliamsSSE.Paper.Transport
end
