import Paper.ClearingRep

/-! # The stationary group and its eventual-equality relation -/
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
variable {y v w : I → ℚ} {i j : ℕ}

def EqualLater (A : Matrix I I ℕ) (x : I → ℚ) (i : ℕ) (y : I → ℚ) (j : ℕ) :=
  ∃ n : ℕ, i ≤ n ∧ j ≤ n ∧ x ᵥ* step A^(n-i) = y ᵥ* step A^(n-j)

theorem Rep.equal (u : Base A r q π) (p : Rep A π x i v) (t : Rep A π y j w) :
    v = w ↔ EqualLater A x i y j := by
  constructor
  · rintro rfl
    let n := i+j+Fintype.card I
    have a := p.advance u (by unfold n; omega : Fintype.card I ≤ n-i)
    have b := t.advance u (by unfold n; omega : Fintype.card I ≤ n-j)
    rw [Nat.add_sub_of_le (by unfold n; omega : i ≤ n)] at a
    rw [Nat.add_sub_of_le (by unfold n; omega : j ≤ n)] at b
    exact ⟨n,by unfold n; omega,by unfold n; omega,a.symm.trans b⟩
  · rintro ⟨n,hi,hj,h⟩
    apply u.cancel p.1 t.1 (j := n)
    have e (a b : I → ℚ) (i : ℕ) (g : Rep A π a i b) (l : i ≤ n) :
        b ᵥ* step A^n = (a ᵥ* step A^(n-i)) ᵥ* π := by
      rw [vecMul_vecMul,(u.fitting.comm.pow_left _).eq,← vecMul_vecMul,
        ← g.2,vecMul_vecMul,← pow_add,Nat.add_sub_of_le l]
    rw [e x v i p hi,e y w j t hj,h]

theorem group_iff (u : Base A r q π) :
    GroupRow A q π v ↔ ∃ x j, Integral x ∧ Rep A π x j v := by
  constructor
  · rintro ⟨p,j,e⟩
    refine ⟨_,q*j,e,p,?_⟩
    rw [vecMul_vecMul,(u.fitting.comm.pow_left _).eq,← vecMul_vecMul,
      show v ᵥ* π = v from p]
  · rintro ⟨x,j,h,g⟩
    exact g.group u h

end WilliamsSSE.Paper.Clearing
end
