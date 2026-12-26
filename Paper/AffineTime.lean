import Paper.AffinePeriod

/-! # Changing the phase of a lag by delaying its forward rectangle -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.AffineLabels
open Williams Williams.Components Matrix Stationary _root_.WilliamsSSE.Paper.Joint
open WilliamsSSE.Signed (Mat)
variable {I J D : Type} [Fintype I] [Fintype J] [Fintype D]
    [DecidableEq I] [DecidableEq J] [DecidableEq D] {m n p k d q N K i j : ℕ}
    {A : Matrix I I ℕ} {B : Matrix J J ℕ} {C : Matrix D D ℕ}
    {U : Matrix I J ℕ} {V : Matrix J I ℕ} {R : Matrix J D ℕ} {S : Matrix D J ℕ}
    {g : I → ℕ} {h : J → ℕ}

theorem clock (A : Matrix I I ℕ) (d : ℕ) : Lag A A (A^d) 1 d := by
  constructor
  · rw [← pow_succ',← pow_succ]
  · rw [Matrix.one_mul,Matrix.mul_one]
  · rw [Matrix.mul_one]
  rw [Matrix.one_mul]

theorem clock_free (x : Mark A) (d : ℕ) : Same x (pre (clock A d) x) := by
  change Realizes x.B x.B (x.V * (A^d * x.U))
  rw [Components.commute x.lag.left,← Matrix.mul_assoc,x.lag.last,← pow_add]
  exact Actions.word (Action.Word.delay _ _)

theorem align (c : Phases g A p) (a : PrimitiveGraph (returnAt g A p))
    (b : Phases h B q) (t : PrimitiveGraph (returnAt h B q))
    (rb : Recurrent B) (ib : Communicates B) (s : Lag A B U V k) :
    p=q ∧ ∃ d : ℕ, Aligned g h (U * B^d) := by
  let x := tagged rb s
  have e := x.arrive c
  have f : PrimitiveGraph (returnAt (x.phase g) B p) :=
    (atPhase c x).lag.primitive (atPhase c x).live a
  have pe := common_period e f b t
  subst q
  obtain ⟨d,z⟩ := align_phase e b ib t
  exact ⟨rfl,d,(x.axes c).1.mul z⟩

end WilliamsSSE.Paper.AffineLabels
end
