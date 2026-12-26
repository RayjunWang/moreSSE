import Paper.TransportMergePair

/-! # Lifting a row whose nonconstant terms vanish at the chosen precision -/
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
variable {A₀ D₀ : Mat n n} {F₀ F₁ F₂ : ℕ → Mat n n}
  {B₀ B₁ B₂ : Matrix (Fin n) (Fin n) Z}

def elementaryLift (P : Matrix (Fin n) (Fin n) Z) (w : (Fin n ↪ ℕ) → St (RingAt N)) :=
  P.det=1 ∧ ∀ e : Fin n ↪ ℕ, ∃ u, Displays e u P ∧ push (reduce N) u=w e

namespace elementaryLift
variable {f g : (Fin n ↪ ℕ) → St (RingAt N)}

theorem stable (a : elementaryLift P f) : Elementary.StableWord P :=
  fun e => ⟨_,(a.2 e).choose_spec.1⟩

theorem mul (a : elementaryLift P f) (b : elementaryLift Q g) :
    elementaryLift (P*Q) (fun e => f e * g e) := by
  refine ⟨by rw [det_mul,a.1,b.1,one_mul],?_⟩
  intro e
  obtain ⟨u,l,s⟩ := a.2 e
  obtain ⟨v,r,t⟩ := b.2 e
  exact ⟨_,l.mul r,by rw [map_mul,s,t]⟩

theorem basic (t : i ≠ j) (x : Z) (N : ℕ) :
    elementaryLift (transvection i j x) (fun e => root (e i) (e j) (reduce N x)) :=
  ⟨det_transvection_of_ne _ _ t _,fun e => ⟨_,Displays.elementary e t _,push_root _ _ _ _⟩⟩

theorem highRow (q : Fin n) (f : Fin n → Z) (s : Finset (Fin n))
    (t : q ∉ s) (c : ∀ i ∈ s, reduce N (f i)=0) :
    elementaryLift (1+∑ i ∈ s, Matrix.single q i (f i)) (fun _ => (1:St (RingAt N))) := by
  induction s using Finset.induction_on with
  | empty =>
    rw [sum_empty,add_zero]
    exact ⟨Matrix.det_one,fun e => ⟨_,Displays.one e,map_one _⟩⟩
  | @insert i s hi ih =>
    rw [mem_insert,not_or] at t
    have a := basic t.1 (f i) N
    have b := ih t.2 (fun j u => c j (mem_insert_of_mem u))
    have z := a.mul b
    have v : Matrix.single q i (f i)*(∑ j ∈ s, Matrix.single q j (f j))=0 := by
      rw [Finset.mul_sum]
      exact sum_eq_zero (fun j _ => Matrix.single_mul_single_of_ne _ _ _ _ (Ne.symm t.1) _)
    have w (e : Fin n ↪ ℕ) : root (e q) (e i) (reduce N (f i))=1 := by
      rw [c _ (mem_insert_self _ _),rzero (e.injective.ne t.1)]
    rw [transvection,Matrix.add_mul,Matrix.one_mul,Matrix.mul_add,Matrix.mul_one,v,add_zero,
      add_assoc,add_comm _ (Matrix.single q i (f i))] at z
    rw [sum_insert hi]
    simpa only [w,mul_one] using z
end elementaryLift

end WilliamsSSE.Paper.Transport
end
