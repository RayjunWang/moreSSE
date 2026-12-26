import Paper.ComparisonSigns

/-! # Commutation on continuation profiles -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Comparison
open Matrix Williams Williams.PositiveDelay WilliamsSSE.Linear
open Williams.Components hiding Allowed Recurrent Phases
open WilliamsSSE.Signed (Chain)
open Prescription (Admissible)
variable {I : Type} [Fintype I] [LinearOrder I] {A : Matrix I I ℕ}
  {q k m n p l : ℕ} {g : I → ℕ} {X Y Z U V W : Matrix I I ℤ}
  {B C : Matrix I I ℕ}
variable {P : Type} [PartialOrder P] [DecidableEq P] {r : I → P}

variable [Fintype P]

theorem Switch.lifts (t : Switch A q X) (ra : Components.Recurrent A) (b : 0<q)
    (a : Linear.Frame A r q) (v : Linear.Pair A A r r q X Y k)
    (j : AllPlus r r (ints A^q) X) : Lifts A A X := by
  obtain ⟨n,h⟩ := (v.hits b a a).mp j
  obtain ⟨x,y,w⟩ := h (q*n) (Nat.le_mul_of_pos_left _ b)
  have u := (a.fills.supp.pow n).mul v.along
  have z := (a.fills.supp.pow n).mul v.across
  rw [← pow_mul] at u z
  have i := ints_nat x
  have k₀ := ints_nat y
  rw [← i] at u
  rw [← k₀] at z
  rw [← i,← k₀,← Nat.mul_add,← Nat.mul_add] at w
  refine (Prescription.lift_iff i).mpr (t.recurrent (PositiveDelay.lag_iff.mp w)
    i (support a u) (support a z) ra ?_)
  exact fun j => support a a.fills.supp j j (a.fills.pos j j le_rfl).ne'

variable {J : Type} [Fintype J]

theorem reorder (ra : Components.Recurrent A) (b : 0<q) (a : Linear.Frame A r q)
    (D : Matrix J J ℕ) (z x y : endos A r q) :
    state D (z*x*y) = state D (z*y*x) := by
  obtain ⟨v,_,p⟩ := dual (z*x*y)
  obtain ⟨u,_,s⟩ := dual (z*y*x)
  have h := interchange a z x y u s
  have i := h.lifts ra b a (p.join s.rev) (quotient_plus a (same_code a z x y) s)
  exact Subtype.ext (Linear.compare p.lag s.lag i)

theorem commute (ra : Components.Recurrent A) (b : 0<q) (a : Linear.Frame A r q)
    (D : Matrix J J ℕ) (x y : endos A r q) :
    Commute (Linear.image A D r q x).unop (Linear.image A D r q y).unop := by
  apply Equiv.ext
  intro u
  obtain ⟨z,rfl⟩ := Linear.onto A D r q u
  change step x (step y (state D z))=step y (step x (state D z))
  rw [act,act,act,act]
  exact reorder ra b a D z y x

end WilliamsSSE.Paper.Comparison
end
