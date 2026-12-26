import Paper.DelayCutoff

/-! # Testing a prescribed rectangle and finding the least delay -/
set_option autoImplicit false
namespace WilliamsSSE.Paper.Words.Delay
open Finset Matrix Williams Williams.Components Williams.PositiveDelay
open WilliamsSSE.Signed (Mat)
variable {m n r k a b d j l : ℕ} {A : Mat m m} {B : Mat n n}
  {P : Mat m n} {Q : Mat n m} {R : Matrix (Fin m) (Fin n) ℤ}


def Fits (A : Mat m m) (B : Mat n n) (R : Z m n) (k a : ℕ) :=
  ∃ P Q, At A B R k a P Q

def Possible (A : Mat m m) (B : Mat n n) (R : Z m n) (k : ℕ) :=
  ∃ a, Fits A B R k a

def desired (B : Mat n n) (R : Z m n) (a : ℕ) := R * ints B ^ a

theorem equivalent :
    Fits A B R k a ↔
    ints (natural (desired B R a)) = desired B R a ∧
      Words.forward A B k (natural (desired B R a)) := by
  constructor
  · rintro ⟨P,Q,h⟩
    have e : desired B R a = ints P := h.eq.symm
    have t : natural (ints P) = P := by ext i j;simp [natural]
    rw [e,t]
    exact ⟨rfl,Q,h.word⟩
  · rintro ⟨e,Q,w⟩
    exact ⟨_,Q,w,e⟩

instance fitsDec : Decidable (Fits A B R k a) := by
  letI := forwardDec A B k (natural (desired B R a))
  exact decidable_of_iff _ equivalent.symm

theorem minimal_early (p : Possible A B R k) : Early B (Nat.find p) := by
  intro b h e
  obtain ⟨P,Q,t⟩ := Nat.find_spec p
  have v : Fits A B R k b := by
    refine ⟨P,Q,t.word,?_⟩
    rw [t.eq,← ints_pow,← ints_pow,e]
  exact h.not_ge (Nat.find_min' p v)

theorem find_bound (p : Possible A B R k) :
    Nat.find p < cutoff A B R k := by
  obtain ⟨P,Q,t⟩ := Nat.find_spec p
  exact below t (minimal_early p)

theorem finite_iff :
    Possible A B R k ↔ ∃ a : Fin (cutoff A B R k), Fits A B R k a := by
  constructor
  · intro p
    exact ⟨⟨_,find_bound p⟩,Nat.find_spec p⟩
  · rintro ⟨a,p⟩
    exact ⟨_,p⟩

instance possibleDec : Decidable (Possible A B R k) :=
  decidable_of_iff _ finite_iff.symm

def delay (A : Mat m m) (B : Mat n n) (R : Z m n) (k : ℕ) : Option ℕ :=
  if p : Possible A B R k then some (Nat.find p) else none

theorem delay_none : delay A B R k = none ↔ ¬ Possible A B R k := by
  unfold delay
  split <;> simp_all

theorem delay_some : delay A B R k = some a ↔
    Fits A B R k a ∧ ∀ b, Fits A B R k b → a ≤ b := by
  constructor
  · unfold delay
    split
    · rename_i p
      intro h
      cases h
      exact ⟨Nat.find_spec p,fun _ => Nat.find_min' p⟩
    simp
  · rintro ⟨t,h⟩
    have p : Possible A B R k := ⟨a,t⟩
    rw [delay,dif_pos p,le_antisymm (Nat.find_min' p t) (h _ (Nat.find_spec p))]

end WilliamsSSE.Paper.Words.Delay
