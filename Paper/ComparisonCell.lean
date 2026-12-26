import Paper.ComparisonRename

/-! # Restricting a signed interchange to a diagonal block -/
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

theorem subpower (h : Filtered g g A) (m i : ℕ) :
    ints (block g i i A)^m = part g g i (ints A^m) :=
  (part_pow i (Prescription.allowed_ints h) m).symm

theorem power_block (h : Filtered g g A) (m i : ℕ) :
    block g i i A^m = block g i i (A^m) := by
  apply ints_inj
  rw [ints_pow,subpower h,← ints_pow]
  rfl

theorem Under.cell (p : Under A q X) (h : Filtered g g A) (i : ℕ) :
    Under (block g i i A) q (part g g i X) := by
  intro j k z
  erw [power_block h q i]
  exact p _ _ z

theorem Move.cell (p : Move A q X) (h : Filtered g g A) (i : ℕ) :
    Move (block g i i A) q (part g g i X) := by
  obtain ⟨Y,k,t,u⟩ := p.lag
  refine ⟨p.supp.cell h i,_,k,?_,u.cell h i⟩
  have y := u.allowed h
  have x := p.supp.allowed h
  have a := Prescription.allowed_ints h
  refine ⟨?_,?_,?_,?_⟩
  · change part g g i (ints A) * _ = _ * part g g i (ints A)
    rw [← part_mul i a x,← part_mul i x a,t.forward]
  · change part g g i (ints A) * _ = _ * part g g i (ints A)
    rw [← part_mul i a y,← part_mul i y a,t.reverse]
  · rw [← part_mul i x y,t.first]
    exact (subpower h _ _).symm
  · rw [← part_mul i y x,t.second]
    exact (subpower h _ _).symm

theorem Switch.cell (p : Switch A q Z) (h : Filtered g g A) (i : ℕ) :
    Switch (block g i i A) q (part g g i Z) := by
  obtain ⟨W,X,Y,V,l,w,x,y,v,t,rfl⟩ := p
  have a := w.supp.allowed h
  have b := x.supp.allowed h
  have c := y.supp.allowed h
  have d := v.supp.allowed h
  refine ⟨_,_,_,_,l,w.cell h i,x.cell h i,y.cell h i,v.cell h i,?_,?_⟩
  · rw [← part_mul i a c,← part_mul i (a.mul c) b,
      ← part_mul i ((a.mul c).mul b) d,t]
    exact (subpower h _ _).symm
  · rw [← part_mul i a b,← part_mul i (a.mul b) c,
      ← part_mul i ((a.mul b).mul c) d]

end WilliamsSSE.Paper.Comparison
end
