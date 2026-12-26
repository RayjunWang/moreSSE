import Paper.LagPolynomial
import Paper.OracleComplete

/-! # The two box searches and the one-box search with all hypotheses discharged -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.ShortLag
open Matrix Williams Williams.Components
variable {A B : Square} {b n k : ℕ}

open Williams.LagSearch

def limitAt (A B : Square) := 2^polynomial (size A+size B)

theorem bound (A B : Square) : Bound A.2 B.2 (limitAt A B) := by
  intro w
  obtain ⟨d,X,Y,_,u,t,a,l⟩ := (explicit (A:=A) (B:=B) le_rfl).2 ((finite_chain A B).mpr w)
  exact ⟨d,X,Y,u,t,a,by rw [commute t.left];exact l⟩

theorem shift (A B : Square) :
    shiftTest A.2 B.2 (limitAt A B)=true ↔ ShiftEquivalent A B := by
  rw [shift_iff]
  apply shift_decision (by unfold limitAt;positivity)
  intro w
  obtain ⟨d,_,u,h⟩ := (explicit (A:=A) (B:=B) le_rfl).1 ((shift_iff A B).mpr w)
  obtain ⟨X,Y,l⟩ := (WilliamsSSE.lag_iff A B d).mp h
  exact ⟨d,X,Y,u,l⟩

theorem strong (A B : Square) :
    strongTest Recognize.oracle A.2 B.2 (limitAt A B)=true ↔ SSE A B :=
  (strong_decision Recognize.correct (bound A B)).trans (finite_chain A B).symm

theorem single (A B : Square) :
    singleTest Recognize.oracle A.2 B.2 (limitAt A B)=true ↔ SSE A B :=
  (finite_integral_search Recognize.correct (bound A B)).trans (finite_chain A B).symm

end WilliamsSSE.Paper.ShortLag
end
