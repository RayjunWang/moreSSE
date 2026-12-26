import Paper.PrescribeStep

/-! # Elimination on the signed rectangle -/
set_option autoImplicit false
namespace WilliamsSSE.Paper.Prescription
open Matrix Williams Williams.PositiveDelay WilliamsSSE.Linear
open Williams.Components hiding Allowed Recurrent Phases
variable {I J K : Type} [Fintype I] [Fintype J] [LinearOrder I] [LinearOrder J]
    {A : Matrix I I ℕ} {B : Matrix J J ℕ} {U : Matrix I J ℕ} {V : Matrix J I ℕ}
    {g : I → ℕ} {h : J → ℕ} {l k p m n : ℕ} {X : Matrix I J ℤ} {Y : Matrix J I ℤ}

def remove (test : Test) :
    ℕ → ∀ {I J : Type} [Fintype I] [Fintype J] [LinearOrder I] [LinearOrder J],
    Matrix I I ℕ → Matrix J J ℕ → Matrix I J ℤ → Bool
  | 0 => fun _ _ _ => true
  | k+1 => fun A B X =>
    if h : (transient (ints A)).Nonempty then
      let x := (transient (ints A)).min' h
      let R := firstFactor A x
      let S := lastFactor A x
      remove test k (S*R) B (ints S*X)
    else if h : (transient (ints B)).Nonempty then
      let x := (transient (ints B)).min' h
      let R := firstFactor B x
      let S := lastFactor B x
      remove test k A (S*R) (X*ints R)
    else classes test A B X

theorem remove_iff {test : Test} (ok : Correct test) (w : Admissible A B X)
    (hn : Fintype.card I + Fintype.card J ≤ n) :
    remove test n A B X = true ↔ Lifts A B X := by
  induction n generalizing I J with
  | zero =>
    have ha : IsEmpty I := Fintype.card_eq_zero_iff.mp (by omega)
    have hb : IsEmpty J := Fintype.card_eq_zero_iff.mp (by omega)
    obtain ⟨k,U,_,_,_,e⟩ := w.witness
    rw [lift_iff e]
    exact ⟨fun _ => empty_realizes (fun i => isEmptyElim i) (fun j => isEmptyElim j),fun _ => rfl⟩
  | succ n ih =>
    rw [remove]
    by_cases h : (transient (ints A)).Nonempty
    · simp only [h]
      let t := (transient (ints A)).min' h
      have e := source w (factors ((transient (ints A)).min'_mem h))
      have lt : Fintype.card (Other t) < Fintype.card I :=
        Fintype.card_subtype_lt (p := fun x => x ≠ t) (x := t) (by simp)
      have ht : Fintype.card (Other t) + Fintype.card J ≤ n := by omega
      exact (ih e.1 ht).trans e.2
    · simp only [h]
      by_cases g : (transient (ints B)).Nonempty
      · simp only [g]
        let t := (transient (ints B)).min' g
        have e := target w (factors ((transient (ints B)).min'_mem g))
        have lt : Fintype.card (Other t) < Fintype.card J :=
          Fintype.card_subtype_lt (p := fun x => x ≠ t) (x := t) (by simp)
        have ht : Fintype.card I + Fintype.card (Other t) ≤ n := by omega
        exact (ih e.1 ht).trans e.2
      · simp only [g]
        exact classes_iff ok w ((recurrent_int A).mp (live (good_ints A) h))
          ((recurrent_int B).mp (live (good_ints B) g))

end WilliamsSSE.Paper.Prescription
