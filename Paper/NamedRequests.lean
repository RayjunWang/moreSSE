import Paper.NamedRepeats

/-! # Testing a requested point image on a specific orbit table -/
set_option autoImplicit false
section
namespace WilliamsSSE.Paper.Named
open Williams Williams.PositiveDelay Williams.Components Stationary Matrix
open WilliamsSSE.Signed (Mat Chain)
variable {m n p k j q i N c d : ℕ} {A : Mat m m} {B : Mat n n} {D₁ : Mat p p}
  {U : Mat m n} {V : Mat n m} {P : Mat n p}
  {X : ZMat m n} {Y : ZMat n m} {Z : ZMat n p} {u v : SG.Vector N}
open Periods Orbits
variable [NeZero d]

abbrev Request (m n : ℕ) := Repetition m × Repetition n

def obey (x : Request m n) (p : Block d A B) : Bool :=
  letI := bases d A
  LagSearch.anyYes fun a : Bases d A => LagSearch.anyYes fun j : Fin d =>
    spells x.1 (rotate a.val j) && spells x.2 (rotate (p.1 a).val (p.2.2 a+j))

def Sends (x : Request m n) (w : Iso (wheel d A) (wheel d B)) :=
  ∃ a, Spells x.1 a ∧ Spells x.2 (w.e a)

theorem obey_iff (x : Request m n) (p : Block d A B) (h : valid p=true) :
    obey x p=true ↔ Sends x (applyBlock p h) := by
  simp only [obey,LagSearch.any_iff,Bool.and_eq_true,spells_iff]
  constructor
  · rintro ⟨a,j,g,k⟩
    exact ⟨_,g,by rw [apply_move];exact k⟩
  rintro ⟨a,g,k⟩
  let b := (wheel d A).origin a
  let j := (wheel d A).phase a
  have q : rotate b.val j=a := (wheel d A).decode a
  exact ⟨b,j,q.symm ▸ g,by rw [← apply_move p h,q];exact k⟩

def agrees (t : Table N A B) (xs : List (Request m n)) : Bool :=
  xs.all fun x => LagSearch.anyYes (fun i => obey x (t i))

theorem agrees_iff (t : Table N A B) (h : passes t=true) (xs : List (Request m n)) :
    agrees t xs=true ↔ ∀ x ∈ xs, ∃ i, Sends x (unpack t h i) := by
  simp only [agrees,List.all_eq_true,LagSearch.any_iff]
  apply forall_congr'
  intro x
  apply forall_congr'
  intro _
  exact exists_congr (fun i => obey_iff x (t i) ((passes_iff t).mp h i))

end WilliamsSSE.Paper.Named
end
