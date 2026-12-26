import Paper.SelfBudget

/-! # Computing the full group of permutations on the marked classes -/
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
open Primrec
variable {α β : Type} [Primcodable α] [Primcodable β]
  {a b₀ c e j₀ : α → ℕ} {P Q R : Family a a}
  {u v w : α → List ℕ} {T : α → List (List ℕ)} {H : α → List Ticket}
  {p₀ q₀ : α → Ticket}

def Correct (a : Code) (w : Report) :=
  SSE (decode a) (decode w.1) ∧ ∃ (r : Recurrent (decode w.1).2)
    (s : Roster (decode w.1).2 w.2.1 w.2.2.1), full (numbered s r) w.2.2.2

theorem correct {a : Code} {w : Report} (h : Cert a w) : Correct a w := by
  obtain ⟨e,r,s,t,b⟩ := h
  have u := Linear.arithmetic (w.1,w.1) r r
  exact ⟨e,r,s,fun f => ⟨fun p => (witness_iff s r).mp (t f p),
    covers_group s r (Linear.sizes (w.1,w.1)) u b⟩⟩

theorem exists_cert (a : Code) : ∃ w, Cert a w := by
  obtain ⟨b,h,r⟩ := recurrent_code (decode a)
  obtain ⟨k,L,s⟩ := Listing.roster r
  obtain ⟨F,t⟩ := full_exists (numbered s r)
  exact ⟨(b,k,L,F),h,r,s,fun f h => (witness_iff s r).mpr ((t f).mp h),full_covers s r t _⟩

theorem compute : ∃ f : Code → Report, Computable f ∧ ∀ a, Correct a (f a) := by
  obtain ⟨f,h,g⟩ := Listing.select (R:=Cert) cert_semi exists_cert
  exact ⟨f,h,fun _ => correct (g _)⟩

end WilliamsSSE.Paper.SelfAction
end
