import Paper.PrescribeReturn

/-! # One primitive block from each irreducible pair -/
set_option autoImplicit false
namespace WilliamsSSE.Paper.Prescription
open Matrix Williams Williams.PositiveDelay WilliamsSSE.Linear
open Williams.Components hiding Allowed Recurrent Phases
variable {I J K : Type} [Fintype I] [Fintype J] [LinearOrder I] [LinearOrder J]
    {A : Matrix I I ℕ} {B : Matrix J J ℕ} {U : Matrix I J ℕ} {V : Matrix J I ℕ}
    {g : I → ℕ} {h : J → ℕ} {l k p m n : ℕ} {X : Matrix I J ℤ} {Y : Matrix J I ℤ}

abbrev Test := ∀ {I J : Type} [Fintype I] [Fintype J] [LinearOrder I] [LinearOrder J],
  Matrix I I ℕ → Matrix J J ℕ → Matrix I J ℤ → Bool

def Correct (test : Test) : Prop :=
  ∀ {I J : Type} [Fintype I] [Fintype J] [LinearOrder I] [LinearOrder J]
    {A : Matrix I I ℕ} {B : Matrix J J ℕ} {X : Matrix I J ℤ},
    PrimitiveGraph A → PrimitiveGraph B → Admissible A B X →
      (test A B X = true ↔ Lifts A B X)

def one (test : Test) (A : Matrix I I ℕ) (B : Matrix J J ℕ) (X : Matrix I J ℤ) (o : I) : Bool :=
  let p := period A o
  let g := label A o p
  let h := transfer (A^p) g X
  test (block g 0 0 (A^p)) (block h 0 0 (B^p)) (part g h 0 (early (A^p) X))

theorem one_iff {test : Test} (ok : Correct test) (w : Admissible A B X)
    (ra : Components.Recurrent A) (rb : Components.Recurrent B)
    (ia : Communicates A) (o : I) :
    one test A B X o = true ↔ Lifts A B X := by
  let p := period A o
  let g := label A o p
  obtain ⟨c,_,_⟩ := computed_phases ra ia o
  have hp : 0 < p := c.positive
  obtain ⟨k,U,V,l,r,e⟩ := w.multiple hp
  have f := computed_choice r ra rb ia o
  have a : Filtered g g (A^p) := c.returns.filtered
  have z := (w.power hp).diagonal a (r.raise hp) e 0
  change test (block g 0 0 (A^p)) (block (transfer (A^p) g X) 0 0 (B^p))
    (part g (transfer (A^p) g X) 0 (early (A^p) X)) = true ↔ _
  rw [transfer_eq a e,late_iff e]
  exact (ok f.source f.target z.1).trans (z.2.trans
    (phase_reduction r ra rb f.first f.last f.aligned).symm)

end WilliamsSSE.Paper.Prescription
