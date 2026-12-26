import Paper.WordShortest

/-! # Shortest word and then least delay for a prescribed rectangle -/
set_option autoImplicit false
namespace WilliamsSSE.Paper.Words.Delay
open Finset Matrix Williams Williams.Components Williams.PositiveDelay
open WilliamsSSE.Signed (Mat)
variable {m n r k a b d j l : ℕ} {A : Mat m m} {B : Mat n n}
  {P : Mat m n} {Q : Mat n m} {R : Matrix (Fin m) (Fin n) ℤ}


def Prescribes (A : Mat m m) (B : Mat n n) (R : Z m n)
    (a : ℕ) (w : WilliamsSSE.Word) :=
  ∃ z ∈ Words.inspect B w A, ints z.1 = desired B R a

def withDelay (A : Mat m m) (B : Mat n n) (R : Z m n) (k a : ℕ)
    (t : Fits A B R k a) : WilliamsSSE.Word :=
  satisfying A B k (fun z => ints z.1 = desired B R a) (by
    obtain ⟨P,Q,h⟩ := t
    exact ⟨P,Q,h.word,h.eq⟩)

theorem withDelay_ok (t : Fits A B R k a) :
    let w := withDelay A B R k a t
    ValidWord ⟨_,A⟩ ⟨_,B⟩ w ∧ w.length = k ∧ Prescribes A B R a w := by
  unfold withDelay
  generalize_proofs p
  exact satisfying_spec A B k (fun z => ints z.1 = desired B R a) p

def shortestFor (A : Mat m m) (B : Mat n n) (R : Z m n) :
    Option (ℕ × WilliamsSSE.Word) :=
  if h : Recognize.existsAt A B R = true then
    let p := Recognize.at_some_length.mp h
    let k := Nat.find p
    let q : Possible A B R k := Nat.find_spec p
    let a := Nat.find q
    some (a,withDelay A B R k a (Nat.find_spec q))
  else none

theorem shortestFor_none : shortestFor A B R = none ↔ ¬ Requested A B R := by
  rw [← word_decision Recognize.correct]
  change shortestFor A B R = none ↔ ¬ Recognize.existsAt A B R = true
  unfold shortestFor
  split <;> simp_all

theorem shortestFor_ok {w : WilliamsSSE.Word}
    (t : shortestFor A B R = some (a,w)) :
    ValidWord ⟨_,A⟩ ⟨_,B⟩ w ∧ Prescribes A B R a w ∧
    (∀ k, Possible A B R k → w.length ≤ k) ∧
    (∀ b, Fits A B R w.length b → a ≤ b) := by
  unfold shortestFor at t
  split at t
  · rename_i h
    let p := Recognize.at_some_length.mp h
    let q : Possible A B R (Nat.find p) := Nat.find_spec p
    have e := withDelay_ok (Nat.find_spec q)
    cases t
    refine ⟨e.1,e.2.2,fun k v => e.2.1.le.trans (Nat.find_min' p v),?_⟩
    intro b hb
    apply Nat.find_min' q
    rwa [e.2.1] at hb
  simp at t

theorem earlier_than {w v : WilliamsSSE.Word}
    (t : shortestFor A B R = some (a,w)) (u : Prescribes A B R b v) :
    w.length < v.length ∨ w.length = v.length ∧ a ≤ b := by
  obtain ⟨z,h,e⟩ := u
  have s : Fits A B R v.length b := ⟨_,_,(inspect_ok h).2,e⟩
  obtain ⟨_,_,p,q⟩ := shortestFor_ok t
  rcases lt_or_eq_of_le (p v.length ⟨b,s⟩) with x|x
  · exact .inl x
  exact .inr ⟨x,q b (by rw [x]; exact s)⟩

end WilliamsSSE.Paper.Words.Delay
