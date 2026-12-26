import Paper.UpperPair

/-! # Equality of the comparison with the product of the two diagonal comparisons -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Upper
open Williams Williams.Restriction Williams.Restriction.Stable
open Williams.Congruence Williams.Congruence.Slots Williams.Congruence.Character
open Williams.Restriction.Truncation WilliamsSSE.Bridge
open WilliamsSSE.Joint (even odd separate pack slots diagBlock)
variable {R S : Type} [CommRing R] [CommRing S] {i j k l : ℕ}
  {z y u v : St R}
open Matrix Finset
variable {I J K : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  [Fintype K] [DecidableEq K] {e : I ↪ ℕ} {d : J ↪ ℕ}
  {A : Matrix I I R} {B : Matrix J J R} {C : Matrix I J R}

theorem over_comparison {p a b : St S} {x w t : St R} (f : R →+* S)
    (P : Over p (pack a b)) (U : Over x (pack u v)) (V : Over y (pack w t)) :
    Over (comparison f p p x y) (pack (comparison f a a u w) (comparison f b b v t)) := by
  have q := ((P.inv.mul (U.map f)).mul P).mul (V.map f).inv
  simp only [pack_inv,pack_map,pack_mul] at q
  exact q

theorem factor_word {p a b : St S} {x w t : St R} (f : R →+* S)
    (P : Over p (pack a b)) (U : Over x (pack u v)) (V : Over y (pack w t))
    (h : project (comparison f p p x y)=1)
    (l : project (comparison f a a u w)=1) (r : project (comparison f b b v t)=1) :
    comparison f p p x y = comparison f a a u w * comparison f b b v t := by
  have t := over_comparison f P U V
  rw [pack,move_central _ l,move_central _ r,← (kernel_central l _).eq] at t
  exact t.rigid h (by rw [map_mul,l,r,one_mul])

theorem graded_map (f : R →+* S) (A : Matrix I I R) (B : Matrix J J R)
    (C : Matrix I J R) :
    f.mapMatrix (fromBlocks A C 0 B) =
    fromBlocks (f.mapMatrix A) (C.map f) 0 (f.mapMatrix B) := by
  ext i j
  rcases i with i|i <;> rcases j with j|j <;> simp

theorem inverse_of {b : R} (h : b*A.det=1) : ∃ D, D*A=1 :=
  ⟨b • A.adjugate,by rw [Matrix.smul_mul,adjugate_mul,smul_smul,h,one_smul]⟩

theorem inv_at (P : Matrix I I Z) (k : ℕ) (h : P.det.coeff 0=1) :
    ∃ D : Matrix I I (RingAt k), D * (reduce k).mapMatrix P=1 := by
  obtain ⟨b,t⟩ := polynomial_inverse k h
  let A := (reduce k).mapMatrix P
  have d : reduce k b * A.det = 1 := by rw [mul_comm,← RingHom.map_det,← map_mul,t]
  exact inverse_of d

end WilliamsSSE.Paper.Upper
end
