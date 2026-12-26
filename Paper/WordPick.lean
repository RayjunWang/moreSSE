import Paper.WordCheck

/-! # Recovering a word subject to a test on its product pair -/
set_option autoImplicit false
namespace WilliamsSSE.Paper.Words
open Williams Williams.Components Williams.PositiveDelay Matrix
open WilliamsSSE.Signed (Mat)
open Finset LinearSets
variable {m n r k l d : ℕ} {A : Mat m m} {B : Mat n n} {C : Mat r r}
  {P : Mat m n} {Q : Mat n m} {U : Mat n r} {V : Mat r n}

variable (A : Mat m m) (B : Mat n n) (k : ℕ) (F : Pair m n → Prop)

def Has := ∃ P Q, Products A B k P Q ∧ F (P,Q)

def Special (w : WilliamsSSE.Word) :=
  w.length = k ∧ ∃ z ∈ inspect B w A, F z

instance specialDec [DecidablePred F] (w : WilliamsSSE.Word) :
    Decidable (Special A B k F w) := by unfold Special; infer_instance

theorem exists_special (p : Has A B k F) : ∃ i, Special A B k F (wordAt i) := by
  obtain ⟨P,Q,h,q⟩ := p
  obtain ⟨w,e,t⟩ := h.realized
  refine ⟨Encodable.encode w,?_⟩
  rw [wordAt,Encodable.encodek,Option.getD_some]
  exact ⟨e,(P,Q),t,q⟩

def satisfying [DecidablePred F] (p : Has A B k F) : WilliamsSSE.Word :=
  wordAt (Nat.find (exists_special A B k F p))

theorem satisfying_spec [DecidablePred F] (p : Has A B k F) :
    let w := satisfying A B k F p
    ValidWord ⟨_,A⟩ ⟨_,B⟩ w ∧ Special A B k F w := by
  have h := Nat.find_spec (exists_special A B k F p)
  refine ⟨?_,h⟩
  obtain ⟨z,a,_⟩ := h.2
  exact (inspect_ok a).1

end WilliamsSSE.Paper.Words

