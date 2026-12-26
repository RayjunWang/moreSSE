import Paper.SaturationValue

/-! # Keeping a specified Steinberg lift through the two boundary shears -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Saturation
open Williams Williams.Components Williams.PositiveDelay Matrix
open Williams.Rounding Williams.Crossing Williams.Rounding.Hub WilliamsSSE.Bridge
open Signed (Mat)
variable {m n N k : ℕ} {A : Mat m m} {I : Type} [Fintype I] [DecidableEq I]
  {s : Estimate.Scale} {r R f : ℝ} {z : Z} {w : S} {L : I → Z}
  {M : Type} [AddCommGroup M] [Module Z M] {u : Fin m → M}

open Williams.Restriction Williams.Restriction.Stable Williams.Restriction.Truncation
open Williams.Congruence
variable {e : I ↪ ℕ} {v y : St (RingAt k)} {P Q T D : Matrix I I Z}
  {a b : I → M}

structure Lift (e : I ↪ ℕ) (v : St (RingAt k)) (P : Matrix I I Z) : Prop where
  det : P.det = 1
  stable : Elementary.StableWord P
  word : ∃ u, Displays e u P ∧ push (reduce k) u = v

namespace Lift

theorem mul (h : Lift e v P) (t : Lift e y Q) : Lift e (v*y) (P*Q) := by
  obtain ⟨u,x,a⟩ := h.word
  obtain ⟨l,b,f⟩ := t.word
  exact ⟨by rw [det_mul,h.det,t.det,one_mul],Elementary.mul h.stable t.stable,
    _,x.mul b,by rw [map_mul,a,f]⟩

theorem identity (e : I ↪ ℕ) (k : ℕ) : Lift (k:=k) e 1 1 :=
  ⟨det_one,Elementary.identity,1,Displays.one _,map_one _⟩

theorem deep (e : I ↪ ℕ) (h : Depth.Word ((Polynomial.X:Z)^k) P) : Lift (k:=k) e 1 P := by
  have z : reduce k ((Polynomial.X : Z)^k) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr (dvd_refl _))
  exact ⟨Congruence.determinant h,(Detection.Together.deep h).left,lifted_zero _ z e h⟩

theorem low (h : Lift e v P) (c : project v = 1) :
    (reduce k).mapMatrix P = 1 := by
  obtain ⟨u,t,rfl⟩ := h.word
  apply (t.changed (reduce k) (Layer.onto _)).unique
  constructor
  · intro g
    rw [c,one_mulVec];rfl
  intro i _ g
  rw [c];rfl

theorem pad (h : Lift e v P) (i : ℕ) (l : ∀ j, e j ≠ i) :
    Lift (extend e i l) v (left P 0) := by
  obtain ⟨u,t,b⟩ := h.word
  exact ⟨by rw [left,det_fromBlocks_zero₂₁,h.det,det_one,one_mul],
    Elementary.padLeft h.stable Unit,u,t.pad i l,b⟩

theorem cut (h : Lift e v P) (i : ℕ) (l : ∀ j, e j ≠ i)
    {c : Matrix I Unit Z} (d : ∀ i j, reduce k (c i j) = 0) :
    Lift (extend e i l) v (left P c) := by
  have a := Lift.deep (k:=k) (extend e i l) (off_upper c fun i j => Phase.divisible (d i j))
  simpa only [left,fromBlocks_multiply,Matrix.one_mul,Matrix.mul_zero,
    Matrix.mul_one,Matrix.zero_mul,add_zero,zero_add,one_mul] using a.mul (h.pad i l)

end Lift

end WilliamsSSE.Paper.Saturation
end
