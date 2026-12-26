import Paper.OracleComplete

/-! # Removing transient vertices before the unrestricted lag search -/
set_option autoImplicit false
namespace WilliamsSSE.Paper.Recognize
open Williams Williams.Components Williams.PositiveDelay Williams.StationaryTriangles
open Signed LocalTest Tables Matrix Finset
variable {m n r k d b : ℕ} {A : Mat m m} {B : Mat n n}
  {U : Mat m n} {V : Mat n m}


variable {I : Type} [Fintype I] [LinearOrder I]

def number (A : Matrix I I ℕ) : Square :=
  ⟨Fintype.card I,A.submatrix (labels I) (labels I)⟩

theorem number_ok (A : Matrix I I ℕ) (h : Components.Recurrent A) :
    Components.Recurrent (number A).2 ∧ Subdivision.SSE A (number A).2 := by
  have q := Corners.rec_change h (labels I)
  have w : Action.Word A A (1 : Matrix I I ℕ) :=
    Action.Word.step 1 A (by simp) (by simp)
  exact ⟨q,(word_equiv w (.refl _) (labels I)).sse⟩

def core : ℕ → ∀ {I : Type} [Fintype I] [LinearOrder I], Matrix I I ℕ → Square
  | 0 => fun A => number A
  | d+1 => fun A =>
    if h : (transient (ints A)).Nonempty then
      let j := (transient (ints A)).min' h
      core d (lastFactor A j * firstFactor A j)
    else number A

def Safe (A : Matrix I I ℕ) (X : Square) :=
  Components.Recurrent X.2 ∧ Subdivision.SSE A X.2

theorem core_ok (A : Matrix I I ℕ) (h : Fintype.card I ≤ d) :
    Components.Recurrent (core d A).2 ∧ Subdivision.SSE A (core d A).2 := by
  induction d generalizing I with
  | zero =>
    apply number_ok
    intro i
    have q := Fintype.card_pos_iff.mpr (show Nonempty I from ⟨i⟩)
    omega

  | succ d ih =>
    change Safe A (core (d+1) A)
    simp only [core]
    by_cases t : (transient (ints A)).Nonempty
    · simp only [dif_pos t]
      let i := (transient (ints A)).min' t
      let R := firstFactor A i
      let S := lastFactor A i
      have size : Fintype.card (Other i) ≤ d := by
        have z := Fintype.card_subtype_lt (p:=fun j => j ≠ i) (x:=i) (by simp)
        exact Nat.le_of_lt_succ (lt_of_lt_of_le z h)
      have e : R*S=A := factors ((transient (ints A)).min'_mem t)
      obtain ⟨p,q⟩ := ih (S*R) size
      exact ⟨p,(Action.Word.step R S e rfl).sse.join q⟩
    · simp only [dif_neg t]
      exact number_ok A ((recurrent_int A).mp (live (good_ints A) t))

theorem core_iff :
    Subdivision.SSE (core m A).2 (core n B).2 ↔ Subdivision.SSE A B := by
  have a := (core_ok A (Fintype.card_fin _).le).2
  have b := (core_ok B (Fintype.card_fin _).le).2
  exact ⟨fun e => (a.join e).join b.rev,fun e => (a.rev.join e).join b⟩

end WilliamsSSE.Paper.Recognize
