import Paper.TransportWord

/-! # Keeping the named columns during a sequence of positive graph moves -/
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

structure Access (E : Mat m m) (u : Fin m → M) (P : Matrix (Fin n) (Fin n) Z)
    (a : Fin n → M) : Prop where
  start : Model (Bridge.turn (ints E)) u
  valid : Valid (castM P)
  marked : ∃ t : Expansion (code (castM P)), ∃ y, Route E t.graph u y ∧ seeds y = a

theorem Access.model (p : Access E a₀ P a) : Model P a := by
  obtain ⟨t,y,w,rfl⟩ := p.marked
  exact (expansion_model p.valid (w.model p.start)).1

theorem Access.aug (p : Access E a₀ P a) : Elementary.layer P 0 = 1 :=
  augmentation p.valid

theorem Access.move (p : Access E a₀ P a) (q : Valid (castM Q))
    {L : Matrix (Fin n) (Fin n) Z}
    (r : Marked (code (castM Q)) (code (castM P)) 1 (castM L))
    (act : Marks.cols a L = b) : Access E a₀ Q b := by
  obtain ⟨t,y,w,rfl⟩ := p.marked
  obtain ⟨s⟩ := nonempty_code q
  have k := r.realize s t
  rw [Matrix.mul_one,Matrix.mul_one] at k
  obtain ⟨x,r₁,e⟩ := Phase.tracks_route s t (w.model p.start) k
  exact ⟨p.start,q,s,x,w.join r₁,e.trans act⟩

theorem Access.companion (p : Access E a₀ P a) {H : ℕ} (u : Fits H P)
    (o : Fin l ≃ Site H (Fin n)) :
    ∃ J : Mat l l, ints J = (Delay.companion H P).submatrix o o ∧
      Route E J a₀ (labels H a ∘ o) := by
  obtain ⟨t,y,w,rfl⟩ := p.marked
  have s : Phase.Rail.Reads (code (castM P)) P :=
    Phase.Rail.reads P (Equiv.refl _) p.valid
  obtain ⟨D,z,r⟩ := Phase.Rail.to_home t (w.model p.start) s u
  refine ⟨_,?_,(w.join r).join (Phase.renumber_route o D _)⟩
  rw [← z]
  rfl

end WilliamsSSE.Paper.Transport
end
