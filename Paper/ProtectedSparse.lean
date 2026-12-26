import Paper.ProtectedInduced

/-! # Logarithmically short separating words and a polynomial vertex bound -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Protected
open Williams Williams.Components Signed Periods Streams
open Matrix Function Finset
open Classical
variable {m n p d b k a i j r s w L u t : ℕ}
variable {A : Mat m m} {x y z : Seq m}
open Williams.Restriction.Windows (Same Repeats)
variable {F G : Finset (Seq m)} {N K e : ℕ}

def Claim (A : Mat m m) (e : ℕ) : Prop :=
  ∃ C : ℕ, ∀ K, e ≤ K → ∃ w F, ∃ f : Family A e w K F,
    w+1 ≤ C*(Nat.log 2 (K+1)+1) ∧
    Fintype.card (Words A (w+1)) ≤ (2*(K+1))^(ceiling A*C) ∧
    Injective f.vertex ∧ Bijective f.succ ∧
    (∀ x y, adjacent (f.vertex x) (f.vertex y) ↔ f.succ x=y) ∧
    ∃ z, ∀ x, f.vertex x ≠ z

theorem sparse [Nonempty (Fin m)] (a : Marker.Full A) (h : SG.Tail A e) : Claim A e := by
  obtain ⟨p,hp,u⟩ := a
  let B := (seed A e).card
  refine ⟨4*(e+B+9)*p+1,?_⟩
  intro K l
  let k := budget e B K
  have r : e+e ≤ 4*width p k := mark_room hp e B K
  obtain ⟨F,f⟩ := protect u hp h l r (enough e B K).1
  have z := logarithmic e B p K
  refine ⟨_,_,f,z,polynomial _ z,f.names,f.permutation,f.induced,?_⟩
  have y : k*p ≤ 4*width p k+1 := by
    unfold width
    nlinarith
  exact f.outside u hp y (f.small.trans_lt (enough e B K).2)

/-- Application to the complement of the marked vertex. -/
theorem complement {I : Type} [Fintype I] [DecidableEq I] {t : Marker.Pin I}
    (a : Marker.Ample n t) (h : SG.Tail (Parallel.numbered t.graph) e) :
    Claim (Parallel.numbered t.core) e := by
  have f : Nonempty I := by obtain ⟨i,_⟩ := a.2.2.1; exact ⟨i⟩
  let _ : Nonempty (Fin (Fintype.card I)) := (Parallel.num I).nonempty
  have w : Marker.Full (Parallel.numbered t.core) := by
    obtain ⟨p,q,g⟩ := a.2.1
    refine ⟨p,q,fun i j => ?_⟩
    rw [Parallel.numbered,← reindex_pow]
    exact g _ _
  apply sparse w
  intro d inst r
  have q : 0 < Parallel.points t.graph d := h d r
  change 0 < Parallel.points t.core d
  rw [Parallel.size] at q ⊢
  rcases le_total d n with y|y
  · rwa [← Parallel.early a d y]
  exact Nat.mul_pos (lt_of_lt_of_le (by decide : 0 < 2) (Parallel.later a d y)) (NeZero.pos _)

end WilliamsSSE.Paper.Protected
end
