import Paper.CentralBound
import Paper.OrderAut
import Paper.PartnerIndex

/-! # Passing from a signed step to a prescribed nonnegative lag -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Central
open Williams Williams.Components Williams.PositiveDelay Williams.StationaryTriangles
open WilliamsSSE.Signed (Mat)
open Second Matrix Finset
open scoped Fin.CommRing Fin.NatCast
variable {n d m p k l : ℕ} {b : Bool} {A : Mat n n}
  {X Y : Matrix (Fin n) (Fin n) ℤ} {R : Type} [CommRing R]
open Stationary
variable {U V B : Mat n n} {a : SG.Vector 2}

theorem word_of_letter (e : X=ints U) (l : X*Y=ints A) (r : Y*X=ints B) :
    SG.WordCost 2 A B U ((SG.rule 2).cost X Y) := by
  refine ⟨0,?_⟩
  rw [pow_zero,one_mul,← e]
  exact WilliamsSSE.Signed.Chain.step l.symm r.symm

theorem delayed_lag (e : X=ints U) (l : X*Y=ints A) (r : Y*X=ints B)
    (w : Y*ints A^k=ints V) : Lag A B U V (k+1) := by
  apply Williams.PositiveDelay.lag_iff.mp
  rw [← e,← w]
  have j : SemiconjBy X (ints B) (ints A) := by
    change X * ints B = ints A * X
    rw [← r,← l,mul_assoc]
  have u : ints B * Y=Y*ints A := by rw [← l,← r,mul_assoc]
  constructor
  · exact j.eq.symm
  · rw [← mul_assoc,u,mul_assoc,← pow_succ',mul_assoc Y,← pow_succ]
  · rw [← mul_assoc,l,pow_succ']
  · rw [mul_assoc,← (j.pow_right k).eq,← mul_assoc,r,pow_succ']

theorem lag_unit (w : IsUnit (ints A)) (p : Lag A A U V k) :
    ∃ x : group A b, matrix x=ints U := by
  have a := Williams.PositiveDelay.lag_iff.mpr p
  have c : Commute (ints U) (ints V) := a.first.trans a.second.symm
  obtain ⟨u,h⟩ := (c.isUnit_mul_iff.mp (by rw [a.first];exact w.pow k)).1
  refine ⟨⟨u,?_,?_⟩,h⟩
  · rw [h]
    exact a.forward
  intro _
  refine ⟨⟨0,U,by rw [h,pow_zero,mul_one]⟩,⟨k,V,?_⟩⟩
  rw [← a.first,← h,← mul_assoc,u.inv_val,one_mul]

def Flat (A : Mat n n) : Prop :=
  ∀ (x : Rep A A) (v : SG.Vector 2), SG.WordCost 2 A A x.U v → v=0

theorem flat_of_charge (w : IsUnit (ints A)) (s : Sparse A)
    (p : ∀ x : group A b, charge x=0) : Flat A := by
  intro x v h
  obtain ⟨y,e⟩ := lag_unit (b:=b) w x.lag
  have t := word_of_letter e (forward_eq y) (reverse_eq y)
  rw [show (SG.rule 2).cost (matrix y) (reverse y)=0 from p y] at t
  have z := SG.invariant h t
  rw [QuotientAddGroup.mk_zero,QuotientAddGroup.eq_zero_iff,s.trivial,AddSubgroup.mem_bot] at z
  exact z


end WilliamsSSE.Paper.Central
end

