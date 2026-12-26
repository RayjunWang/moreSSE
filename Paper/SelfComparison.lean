import Paper.SelfProbe

/-! # Cancellation of a common comparison at a marked partner -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.SelfAction
open Williams Williams.PositiveDelay Williams.Components Matrix _root_.WilliamsSSE.Paper.Joint
open WilliamsSSE.Signed (Mat)
open WilliamsSSE.Linear (Lifts natural_iff postpone concat)
variable {m n p k l j q i N b d K : ℕ} {A : Mat m m} {B : Mat n n}
  {U V W Y : Mat m m} {X Z : Matrix (Fin m) (Fin m) ℤ} {E : Type}

theorem at_mark {I : Type} [Fintype I] [DecidableEq I] {C : Matrix I I ℕ}
    {P Q : Matrix I (Fin m) ℤ} {H R : Matrix (Fin m) I ℤ}
    (s : Williams.PositiveDelay.Signed (ints C) (ints A) P H k)
    (t : Williams.PositiveDelay.Signed (ints C) (ints A) Q R l)
    (g : Lifts C C (P*R)) (T : Matrix (Fin m) I ℤ) :
    Lifts C C (P*T) ↔ Lifts C C (Q*T) := by
  have f := Lifts.cancel (C:=C) (Y:=Q*T) (concat s t.flip) g
  rw [← Matrix.mul_assoc,Matrix.mul_assoc P,t.second,← intertwine s.forward,
    Matrix.mul_assoc,postpone] at f
  exact f

theorem equal_views (s : Lag A A U V k) (t : Lag A A W Y l)
    (h : ints Y ∈ view A (ints U)) : view A (ints U) = view A (ints W) := by
  ext Z
  unfold view
  simp only [Set.mem_ofPred_eq]
  apply forall_congr'
  intro x
  have a := (cast_mark x).flip
  have f := concat a (Williams.PositiveDelay.lag_iff.mpr s)
  have g := concat a (Williams.PositiveDelay.lag_iff.mpr t)
  have z := h x
  simp only [Matrix.mul_assoc] at z
  have u : Lifts x.B x.B ((ints x.V * ints U) * (ints Y * ints x.U)) := by
    rw [Matrix.mul_assoc];exact z
  simpa only [Matrix.mul_assoc] using at_mark f g u (Z * ints x.U)

end WilliamsSSE.Paper.SelfAction
end
