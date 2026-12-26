import Paper.WordPick
import Paper.OracleTotal

/-! # Finding an unrestricted shortest word -/
set_option autoImplicit false
namespace WilliamsSSE.Paper.Words
open Williams Williams.Components Williams.PositiveDelay Matrix
open WilliamsSSE.Signed (Mat)
open Finset LinearSets
variable {m n r k l d : ℕ} {A : Mat m m} {B : Mat n n} {C : Mat r r}
  {P : Mat m n} {Q : Mat n m} {U : Mat n r} {V : Mat r n}


local instance can (A : Mat m m) (B : Mat n n) (k : ℕ) : Decidable (Length A B k) :=
  lengthDec A B k

def anyWord (A : Mat m m) (B : Mat n n) (k : ℕ) (h : Length A B k) : WilliamsSSE.Word :=
  satisfying A B k (fun _ => True) (by
    obtain ⟨P,Q,h⟩ := h
    exact ⟨P,Q,h,trivial⟩)

theorem anyWord_ok (h : Length A B k) :
    ValidWord ⟨_,A⟩ ⟨_,B⟩ (anyWord A B k h) ∧ (anyWord A B k h).length = k := by
  unfold anyWord
  generalize_proofs p
  have t := satisfying_spec A B k (fun _ => True) p
  exact ⟨t.1,t.2.1⟩

def shortest (A : Mat m m) (B : Mat n n) : Option WilliamsSSE.Word :=
  if h : Recognize.general A B = true then
    let p := Recognize.general_lengths.mp h
    some (anyWord A B (Nat.find p) (Nat.find_spec p))
  else none

theorem shortest_none : shortest A B = none ↔ ¬ SSE ⟨_,A⟩ ⟨_,B⟩ := by
  rw [finite_chain,← Recognize.general_iff]
  unfold shortest
  split <;> simp_all

theorem shortest_ok {w : WilliamsSSE.Word} (p : shortest A B = some w) :
    ValidWord ⟨_,A⟩ ⟨_,B⟩ w ∧
    ∀ v, ValidWord ⟨_,A⟩ ⟨_,B⟩ v → w.length ≤ v.length := by
  unfold shortest at p
  split at p
  · rename_i t
    have x := Recognize.general_lengths.mp t
    have q := anyWord_ok (Nat.find_spec x)
    cases p
    exact ⟨q.1, fun v h => q.2.le.trans (Nat.find_min' x (of_valid h))⟩
  simp at p

end WilliamsSSE.Paper.Words

