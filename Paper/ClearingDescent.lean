import Paper.ClearingRecovery

/-! # Lifting an integral intertwiner by the inverse return time -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Clearing
open Williams.PositiveDelay Williams.Components Matrix
variable {I J P : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
  {A : Matrix I I ℕ} {B : Matrix J J ℕ} {U : Matrix I J ℕ} {V : Matrix J I ℕ}
  {C : Matrix I I ℤ} {D : Matrix J J ℤ} {Z : Matrix I J ℤ} {Y : Matrix J I ℤ}
  {q k n m a b d : ℕ}
variable [PartialOrder P] {r : I → P} {s : J → P}
  {E : Type} [Fintype E] {l : E → P}
  {π : Matrix I I ℚ} {ρ : Matrix J J ℚ}
  {X : Matrix I J ℚ} {W : Matrix J I ℚ}
  {x : I → ℚ}

omit [DecidableEq I] [DecidableEq J] in
theorem rat_comm (h : ints A * Z = Z * ints B) :
    step A * rat Z = rat Z * step B := by
  rw [step,step,← rat_mul,← rat_mul,h]

theorem descend (u : Base A r q π) (v : Base B s q ρ)
    (h : ints A * Z = Z * ints B) (hs : Williams.PositiveDelay.Allowed r s Z)
    (hi : StableOrder.length I ≤ q*n) (hj : StableOrder.length J ≤ q*n) (a : ℕ) :
    ∃ X, Map A B r s q π ρ X ∧ Reads B q (a+n) X (ints A^(q*n)*Z) := by
  obtain ⟨T,g⟩ := v.back
  let X := π * rat Z * (ρ*T^a)
  have c := rat_comm h
  have y : Reads B q (a+n) X (ints A^(q*n)*Z) := by
    rw [Reads,rat_mul,rat_pow,Nat.mul_add,pow_add]
    change step A ^ (q*n)*rat Z = π * rat Z * (ρ*T^a) * _
    rw [Matrix.mul_assoc (π*rat Z),← Matrix.mul_assoc (ρ*T^a),v.redo g,
      v.hits hj,Matrix.mul_assoc π,← move c,← Matrix.mul_assoc,u.hits hi]
  refine ⟨X,recover ?_ ?_ ?_ ?_ y,y⟩
  · unfold X
    rw [← Matrix.mul_assoc,← Matrix.mul_assoc π π,u.fitting.idem]
  · have e : Commute ρ T := g.fix.trans g.fixed.symm
    unfold X
    rw [Matrix.mul_assoc _ (ρ*T^a),Matrix.mul_assoc ρ,← (e.pow_right a).eq,
      ← Matrix.mul_assoc ρ,v.fitting.idem]
  · have e : Commute (step B) (ρ*T^a) :=
      v.fitting.comm.mul_right (g.comm.pow_right a)
    unfold X
    rw [← Matrix.mul_assoc,← Matrix.mul_assoc (step A) π,u.fitting.comm.eq,Matrix.mul_assoc π,
      c,← Matrix.mul_assoc π,Matrix.mul_assoc (π*rat Z),e.eq,← Matrix.mul_assoc (π*rat Z) (ρ*T^a)]
  · exact (u.support.comp (supported.mpr hs)).comp (v.support.comp (g.support.pow _))

end WilliamsSSE.Paper.Clearing
end
