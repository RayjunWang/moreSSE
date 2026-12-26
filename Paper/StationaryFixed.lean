import Paper.StationaryPrescribed
import Paper.PosLagReverse

/-! # An inverse lag with fixed first rectangle and explicit bit bound -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Stationary
open Williams Williams.PositiveDelay Matrix
open WilliamsSSE.Signed (Mat)
variable {m n a b r t k l i j : ℕ} {A : Mat m m} {B : Mat n n}
  {X : ZMat m n} {Y : ZMat n m} {e : D B ≃ₗ[ℤ] D A}

theorem Prescribed.lag (g : Prescribed A B X) :
    ∃ Y k, PositiveDelay.Signed (ints A) (ints B) X Y k := by
  obtain ⟨h,e,q,f⟩ := g
  obtain ⟨Y,b,u,r⟩ := signed_matrix e.symm.toLinearMap q.inv
  have l := f.comp r
  have t := r.comp f
  have A' : e.toLinearMap.comp e.symm.toLinearMap = LinearMap.id :=
    LinearMap.ext (fun z => e.apply_symm_apply z)
  have B' : e.symm.toLinearMap.comp e.toLinearMap = LinearMap.id :=
    LinearMap.ext (fun z => e.symm_apply_apply z)
  rw [A',Nat.zero_add] at l
  rw [B',Nat.add_zero] at t
  obtain ⟨i,hi⟩ := l.id_pow
  obtain ⟨j,hj⟩ := t.id_pow
  refine ⟨ints B^(i+j)*Y,i+j+b,h,?_,?_,?_⟩
  · rw [← Matrix.mul_assoc,← pow_succ',pow_succ,Matrix.mul_assoc,u,Matrix.mul_assoc]
  · rw [← Matrix.mul_assoc,← intertwine h,Matrix.mul_assoc,Nat.add_comm i j,pow_add (ints A) j i,
      Matrix.mul_assoc,hi,← pow_add,← pow_add,Nat.add_assoc]
  rw [Matrix.mul_assoc,pow_add (ints B) i j,Matrix.mul_assoc,hj,← pow_add,← pow_add,Nat.add_assoc]

theorem fixed_lag_iff :
    Prescribed A B X ↔ ∃ Y k, PositiveDelay.Signed (ints A) (ints B) X Y k :=
  ⟨Prescribed.lag,fun ⟨_,_,z⟩ => from_lag z⟩

theorem specified_inverse (f : Pivot.Small a (ints A)) (g : Pivot.Small b (ints B))
    (h : Pivot.Small t X) (p : Prescribed A B X) :
    ∃ V, PositiveDelay.Signed (ints A) (ints B) X V (PosLag.lag m n t) ∧
      Pivot.Small (PosLag.numeratorBits m n t a b) V := by
  obtain ⟨Y,k,y⟩ := p.lag
  obtain ⟨W,δ,z⟩ := PosLag.choose_pivot h
  exact ⟨_,z.signed y,z.size f g⟩

end WilliamsSSE.Paper.Stationary
end
