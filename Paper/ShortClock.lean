import Paper.ShortMotion

/-!
# Reversing a marked move needs only the time relation
-/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.ShortEdges
open Williams Williams.Components WilliamsSSE.Bridge WilliamsSSE.Signed WilliamsSSE.Paper
open Matrix Polynomial Periods Decoration
open scoped Fin.CommRing Fin.NatCast
variable {m n l d : ℕ} {A : Mat m m} {B : Mat n n} {g : Fin m → Fin n}
open Williams.PositiveDelay
variable {M : Type} [AddCommGroup M] [Module Z M] {a : Fin m → M} {b : Fin n → M}

def Timed (A : Mat m m) (a : Fin m → M) : Prop :=
  (X:Z) • Marks.cols a (cm (ints A)) = a

theorem Timed.iterate (t : Timed A a) (n : ℕ) :
    (X:Z)^n • Marks.cols a (cm (ints A ^ n)) = a := by
  rw [cm_pow]
  induction n with
  | zero => simp only [pow_zero,one_smul,cols_id]
  | succ n ih =>
    rw [pow_succ,pow_succ,cols_mul,mul_smul,smul_comm,← cols_scaled,ih]
    exact t

theorem Timed.later (t : Timed A a) (U : Mat m n) (j k : ℕ) :
    (X:Z)^(j+k) • Marks.cols a (cm (ints (A^k * U))) =
    (X:Z)^j • Marks.cols a (cm (ints U)) := by
  rw [ints_mul,ints_pow,cm_mul,cols_mul,pow_add,mul_smul,← cols_scaled,t.iterate]

theorem Motion.back {u : Moves A B} (s : Motion A B a b u) (t : Timed A a) :
    Transport.Follows B A b a (Decoration.inverse u) := by
  obtain ⟨P,w,rfl⟩ := s
  obtain ⟨j,Q,r,h⟩ := w.delayed.back
  rw [pow_zero,Matrix.one_mul] at r
  obtain ⟨k,V,l,_⟩ := Actions.inverse_word w.word
  have step : A^k * (P*Q) = A^(j+k) := by
    rw [(w.word.join r.word).comm_pow,← l.first,Matrix.mul_assoc,
      ← Matrix.mul_assoc Q,h,← Matrix.mul_assoc,← w.word.comm_pow,Matrix.mul_assoc,l.first,pow_add]
  refine ⟨j,Q,r,?_⟩
  rw [← cols_mul,← cm_mul,← ints_mul,← t.later _ j k,step,ints_pow,t.iterate]

end WilliamsSSE.Paper.ShortEdges
end
