import Paper.TransportBatch

/-! # Both lifts for a complete column clearing -/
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

theorem clear_pair (c : Valid (castM P)) (pn : p ∉ s) (nd : s.Nodup)
    (u : ∀ i ∈ s, f (e i)=reduce N (P i p)*recip (reduce N (P p p))) :
    Valid (castM (clear N P p s)) ∧
    Motion e P (clear N P p s) ((family _).col (e p) f (s.map e))⁻¹ 1 ∧
    Motion e Pᵀ (clear N P p s)ᵀ 1 ((family _).row (e p) f (s.map e)) := by
  induction s generalizing P with
  | nil =>
    simp only [clear_empty,List.map_nil,Roots.row,Roots.col,inv_one]
    exact ⟨c,Motion.refl _ _ _,Motion.refl _ _ _⟩
  | cons i s ih =>
    rw [List.mem_cons,not_or] at pn
    rw [List.nodup_cons] at nd
    have g := e.injective.ne (Ne.symm pn.1)
    have a := repeated c (Ne.symm pn.1) e N N
    have d : reduce N (param N P i p)= -f (e i) := by
      rw [param_value N (Ne.symm pn.1),u i (by simp)]
    obtain ⟨z,l,r⟩ := ih a.valid pn.2 nd.2 (by
      intro j t
      have ji : j ≠ i := fun k => nd.1 (k ▸ t)
      rw [u j (by simp [t]),transvection_mul_apply_of_ne _ _ _ _ ji,
        transvection_mul_apply_of_ne _ _ _ _ pn.1])
    have b := a.left.join l
    have w := a.right.join r
    rw [d,rneg g,one_mul] at b
    rw [map_neg,d,neg_neg,one_mul] at w
    rw [clear_next (Ne.symm pn.1) nd.1,List.map_cons,Roots.row_cons _ g,Roots.col,
      _root_.mul_inv_rev]
    exact ⟨z,b,w⟩

end WilliamsSSE.Paper.Transport
end
