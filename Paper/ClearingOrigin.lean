import Paper.ClearingDescent

/-! # Recovering the original action on stable rows -/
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

theorem reaches (u : Base A r q π) (v : Base B s q ρ)
    (t : step A * X = X * step B) : π*X*ρ = π*X := by
  obtain ⟨T,g⟩ := u.back
  let l := StableOrder.length J
  have ha : l ≤ q*l := Nat.le_mul_of_pos_left _ u.order
  have m : step B^(q*l)*ρ = step B^(q*l) :=
    ((v.fitting.comm.pow_left _).eq).trans (v.hits ha)
  conv_lhs => rw [← u.redo g l,Matrix.mul_assoc (π*T^l),move t,
    Matrix.mul_assoc,Matrix.mul_assoc X,m,← move t,← Matrix.mul_assoc,u.redo g l]

theorem original (u : Base A r q π) (v : Base B s q ρ)
    (t : ints A * Z = Z * ints B) (f : Map A B r s q π ρ X)
    (g : Reads B q n X (ints A^(q*n)*Z)) : X=π*rat Z := by
  obtain ⟨T,l⟩ := v.back
  have e := rat_comm t
  have a : π * rat Z * step B^(q*n) = X * step B^(q*n) := by
    rw [← g,rat_mul,rat_pow]
    change π * rat Z * step B^(q*n) = step A^(q*n)*rat Z
    rw [Matrix.mul_assoc,← move e]
    have p : step A^(q*n)*rat Z = X*step B^(q*n) := by
      rw [← g,rat_mul,rat_pow]; rfl
    rw [p,← Matrix.mul_assoc,f.project]
  calc
    X = X*(ρ*step B^(q*n)*T^n) := by rw [v.undo l n,f.range]
    _ = π*rat Z*(ρ*step B^(q*n)*T^n) := by
      rw [← Matrix.mul_assoc,← Matrix.mul_assoc,f.range,← a,
        ← Matrix.mul_assoc (π*rat Z),← Matrix.mul_assoc (π*rat Z),reaches u v e]
    _ = π*rat Z := by rw [v.undo l n,reaches u v e]

end WilliamsSSE.Paper.Clearing
end
