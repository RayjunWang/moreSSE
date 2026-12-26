import Paper.CheckSign

/-! # The sign test gives the exact promise needed by the prescribed-map decision -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Machine
open Polynomial
variable {X Y Z : Type} {n f g a b : X → ℕ}
variable {Γ : View X} {Δ : View Y} {Θ : View Z}
open Matrix Williams Williams.PositiveDelay

theorem admits {I J P : Type} [Fintype I] [Fintype J] [LinearOrder I] [LinearOrder J]
    [PartialOrder P] [Fintype P] [DecidableEq P]
    {A : Matrix I I ℕ} {B : Matrix J J ℕ} {r : I → P} {s : J → P}
    {U : Matrix I J ℤ} {V : Matrix J I ℤ} {q k : ℕ}
    (c : 0<q) (a : Linear.Frame A r q) (b : Linear.Frame B s q) (h : Linear.Pair A B r s q U V k) :
    AllPlus r s (ints A^q) U ↔ Prescription.Admissible A B U := by
  constructor
  · intro e
    obtain ⟨t,g⟩ := (h.hits c a b).mp e
    obtain ⟨x,y,w⟩ := g t le_rfl
    have i := ints_nat x
    have j := ints_nat y
    rw [← i,← j] at w
    exact ⟨h.lag.forward,_,_,_,_,PositiveDelay.lag_iff.mp w,i⟩
  rintro ⟨_,t,P,Q,l,r,e⟩
  have g := (good_ints A).later (show Good (ints A^t*U) by rw [← e]; exact good_ints _)
    (Nat.le_mul_of_pos_left t c)
  rw [pow_mul] at g
  exact all_plus_of_good h.raised a.onto b.onto a.fills b.fills h.along h.across g

theorem from_lift {I J : Type} [Fintype I] [Fintype J] [LinearOrder I] [LinearOrder J]
    {A : Matrix I I ℕ} {B : Matrix J J ℕ} {U : Matrix I J ℤ}
    (h : Linear.Lifts A B U) (e : ints A * U = U * ints B) :
    Prescription.Admissible A B U := by
  obtain ⟨t,P,w,i⟩ := h
  obtain ⟨l,Q,r,_⟩ := Actions.inverse_word w
  exact ⟨e,_,_,_,_,r,i⟩

end WilliamsSSE.Paper.Machine
end
