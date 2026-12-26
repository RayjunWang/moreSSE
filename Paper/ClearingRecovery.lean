import Paper.ClearingCriterion

/-! # Detecting the inverse equations after clearing -/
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

theorem recover (p : π * X = X) (l : X * ρ = X)
    (c : step A * X = X * step B) (a : Supports r s X) (g : Reads B q n X Z) :
    Map A B r s q π ρ X := by
  refine ⟨p,l,c,?_,fun _ _ _ h e => a.maps h e⟩
  rintro x ⟨_,m,h⟩
  refine ⟨by rw [Stable,vecMul_vecMul,l],m+n,?_⟩
  have e := h.mul Z
  rw [vecMul_vecMul,g,← Matrix.mul_assoc,move c,Matrix.mul_assoc,
    ← pow_add,← Nat.mul_add,← vecMul_vecMul] at e
  exact e

theorem cancel_end (u : Base A r q π) {M : Matrix I I ℚ} (l : M*π=M)
    (h : M*step A^(q*n)=step A^(q*n)) (a : StableOrder.length I ≤ q*n) :
    M = π := by
  obtain ⟨T,g⟩ := u.back
  calc
    M = M*π := l.symm
    _ = M*(π*step A^(q*n)*T^n) := by rw [u.undo g n]
    _ = π := by
      rw [← Matrix.mul_assoc,← Matrix.mul_assoc,l,h]
      have e := u.undo g n
      rwa [u.hits a] at e

theorem multiply (u : Base A r q π) (l : Reads B q a X Z) (t : Reads A q b W Y)
    (e : StableOrder.length I ≤ q*(a+b)) (h : Z*Y = ints A^(q*(a+b)))
    (g : Map B A s r q ρ π W) : X*W=π := by
  apply cancel_end u _ _ e
  · rw [Matrix.mul_assoc,g.range]
  have r := congrArg rat h
  rw [rat_mul,l,t,rat_pow,Matrix.mul_assoc,← Matrix.mul_assoc (step B^_),move g.comm,
    Matrix.mul_assoc W,← pow_add,← Nat.mul_add,← Matrix.mul_assoc X] at r
  exact r

end WilliamsSSE.Paper.Clearing
end
