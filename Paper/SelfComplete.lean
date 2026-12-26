import Paper.SelfMember

/-! # Certifying completeness using the finite self-lag boxes -/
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

open LagSearch (limit)

def covers (A : Mat m m) (K : ℕ) (L : List Ticket) (F : List (List ℕ)) (d : ℕ) :=
  ∀ u ∈ BoxSearch.lists (flatten (limit A A d)),
    ∀ v ∈ BoxSearch.lists (flatten (limit A A d)),
      ¬ Lag A A (rectangle m m u) (rectangle m m v) (d+(d+d)) ∨
      ∃ f ∈ F, displays K L (rectangle m m u) (rectangle m m v) (d+(d+d)) f

theorem full_covers (s : Roster A K L) (r : Recurrent A) (h : full (numbered s r) F)
    (d : ℕ) : covers A K L F d := by
  intro u _ v _
  by_cases t : Lag A A (rectangle m m u) (rectangle m m v) (d+(d+d))
  · exact .inr ⟨_,(h _).mpr ⟨_,(numbered s r).permutation_mem t,rfl⟩,
      (displays_iff s r t).mpr rfl⟩
  exact .inl t

theorem covers_group (s : Roster A K L) (r : Recurrent A)
    (v : Linear.Parameters) (z : Linear.Ready A A v.1 v.2.1 v.2.2)
    (h : covers A K L F (threshold m K v)) (t : shownBy (numbered s r) f) : f ∈ F := by
  obtain ⟨p,⟨U,V,k,w,eq⟩,rfl⟩ := t
  have e : p=(numbered s r).permutation w := by
    apply Equiv.ext
    intro i
    obtain ⟨x,rfl⟩ := (numbered s r).onto i
    rw [eq,(numbered s r).permutation_apply]
  have b := boxed (numbered s r) r v z w
  rw [Fintype.card_fin] at b
  obtain ⟨x,y,g,a⟩ := b
  have j := h _ (BoxSearch.covers (LagSearch.value_le x))
    _ (BoxSearch.covers (LagSearch.value_le y))
  rw [rectangle_flatten,rectangle_flatten] at j
  obtain ⟨u,hu,ht⟩ := j.resolve_left (fun n => n g)
  rw [(displays_iff s r g).mp ht,a,← e] at hu
  exact hu

end WilliamsSSE.Paper.SelfAction
end
