import Paper.ListingDistinct

/-! # Forgetting the marking and covering all sizes, including transient vertices -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Listing
open Williams Williams.Components Primrec Checks
open Signed (Mat)
open Relation
variable {α β : Type} [Primcodable α] [Primcodable β]
  {N m n r k d i j : ℕ} {A : Mat m m}
  {v x y z w : List ℕ}

variable {a b c f l j₀ : α → ℕ} {P : Family a a}
  {X Y : (x : α) → SG.Vector (b x)}
  {u v₀ w₀ : α → List ℕ} {T : α → List (List ℕ)}

open Corners
open WilliamsSSE.Paper.Joint (Count)
variable {I : Type} [Fintype I] [DecidableEq I] {B : Matrix I I ℕ}

open WilliamsSSE.Paper.Joint (Mark tagged Same)
open Actions (compose)

variable {L : List Ticket} {p q : Ticket}

open Partners
variable {X₀ Y₀ : Square} {F G : ℕ → Code} {u₀ : List Code} {t : Code}

def Cover (X : Square) (k : ℕ) (F : ℕ → Code) :=
  ∀ Y : Square, ShiftEquivalent X Y ↔ ∃ i < k, SSE Y (decode (F i))

def endpoints (L : List Ticket) (i : ℕ) : Code := (L.getD i default).1
def table (v : List Code) (i : ℕ) : Code := v.getD i default

theorem move_source (e : SSE X₀ Y₀) (h : Cover Y₀ k F) : Cover X₀ k F := by
  intro Z
  rw [← h Z]
  exact ⟨join (sse_implies_shiftEquivalent _ _ (back e)),join (sse_implies_shiftEquivalent _ _ e)⟩

theorem Roster.cover (s : Roster A k L) (r : Recurrent A) :
    Cover ⟨m,A⟩ k (endpoints L) := by
  intro Y
  constructor
  · intro h
    let x : Partner ⟨m,A⟩ := ⟨Y,h⟩
    let z := assign (recurrent x).property
    obtain ⟨i,b⟩ := s.covers r (tagged (live x) z.lag)
    refine ⟨i,i.isLt,(at_core x).trans ?_⟩
    exact realizes_sse (U:=z.V*first m (L.getD i default)) b
  rintro ⟨i,t,h⟩
  have e := (s.2.1 i t).2
  exact join (is_partner (A:=⟨m,A⟩) (B:=decode (endpoints L i))
    ⟨_,_,_,0,e⟩) (sse_implies_shiftEquivalent _ _ (back h))

def Included (n k : ℕ) (F G : ℕ → Code) :=
  ∀ i < n, ∃ j < k, SSE (decode (F i)) (decode (G j))

theorem Cover.self (h : Cover X₀ k F) (i : ℕ) (hi : i < k) :
    ShiftEquivalent X₀ (decode (F i)) := (h _).mpr ⟨i,hi,.refl⟩

theorem Cover.sub (h : Cover X₀ n F) (t : Cover X₀ k G) : Included n k F G :=
  fun i a => (t _).mp (h.self i a)

theorem Cover.move (h : Cover X₀ n F) (a : Included n k F G) (b : Included k n G F) :
    Cover X₀ k G := by
  intro Y
  rw [h]
  constructor
  · rintro ⟨i,e,u⟩
    obtain ⟨j,t,q⟩ := a i e
    exact ⟨j,t,u.trans q⟩
  rintro ⟨i,e,u⟩
  obtain ⟨j,t,q⟩ := b i e
  exact ⟨j,t,u.trans q⟩

end WilliamsSSE.Paper.Listing
end
