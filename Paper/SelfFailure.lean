import Paper.SelfRoster

/-! # Recognizing incorrect entries in a proposed permutation -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.SelfAction
open Williams Williams.PositiveDelay Williams.Components Matrix _root_.WilliamsSSE.Paper.Joint
open WilliamsSSE.Signed (Mat)
open WilliamsSSE.Linear (Lifts natural_iff postpone concat)
variable {m n p k l j q i N b d K : ℕ} {A : Mat m m} {B : Mat n n}
  {U V W Y : Mat m m} {X Z : Matrix (Fin m) (Fin m) ℤ} {E : Type}
open Listing (Ticket row asMark Roster)
open Checks
variable {L : List Ticket} {t t' : Ticket} {f : List ℕ} {F : List (List ℕ)}

def rejects (U V : Mat m m) (k : ℕ) (p q : Ticket) :=
  Recurrent (decode p.1).2 ∧ Recurrent (decode q.1).2 ∧
  Lag (decode p.1).2 (decode q.1).2
    (Listing.last m p * V * Listing.first m q)
    (Listing.last m q * (U * Listing.first m p)) (q.2.1+(p.2.1+k)) ∧
  ¬ Realizes (decode p.1).2 (decode q.1).2 (Listing.last m p * V * Listing.first m q)

theorem rejects_iff (s : Roster A K L) (r : Recurrent A)
    (w : Lag A A U V k) (i j : Fin K) :
    rejects U V k (L.getD i.val default) (L.getD j.val default) ↔
      (numbered s r).permutation w i ≠ j := by
  let c := numbered s r
  have h : rejects U V k (L.getD i.val default) (L.getD j.val default) ↔
      ¬ Same (pre w (row s i)) (row s j) :=
    ⟨fun g => g.2.2.2,fun l => ⟨(row s i).live,(row s j).live,
      Actions.compose (pre w (row s i)).lag.flip (row s j).lag,l⟩⟩
  rw [h,c.test,← c.permutation_apply]
  change c.permutation w (c.pay (row s i)) ≠ c.pay (row s j) ↔ _
  rw [show c.pay (row s i)=i from numbered_row s r i,
    show c.pay (row s j)=j from numbered_row s r j]

def displays (K : ℕ) (L : List Ticket) (U V : Mat m m) (k : ℕ) (f : List ℕ) :=
  f.length=K ∧ ∀ i < K, ∀ j < K,
    f.getD i 0=j ∨ rejects U V k (L.getD i default) (L.getD j default)

end WilliamsSSE.Paper.SelfAction
end
