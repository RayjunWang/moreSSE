import Paper.ClearingMaps

/-! # The two cleared matrices and their literal identities -/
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

def Reads (B : Matrix J J ℕ) (q a : ℕ) (X : Matrix I J ℚ) (Z : Matrix I J ℤ) :=
  rat Z = X * step B ^ (q*a)

omit [DecidableEq I] in
theorem Reads.row (g : Reads B q a X Z) (x : I → ℚ) :
    x ᵥ* rat Z = (x ᵥ* X) ᵥ* step B ^ (q*a) := by rw [g,vecMul_vecMul]

theorem Reads.action (f : Map A B r s q π ρ X) (g : Reads B q a X Z) (x : I → ℚ) :
    x ᵥ* rat Z = ((x ᵥ* π) ᵥ* X) ᵥ* step B ^ (q*a) := by
  rw [g.row,vecMul_vecMul x π X,f.project]

theorem Reads.comm (f : Map A B r s q π ρ X) (g : Reads B q a X Z) :
    ints A * Z = Z * ints B := by
  apply rat_inj
  rw [rat_mul,rat_mul,g]
  change step A * (X * step B ^ (q*a)) = X * step B ^ (q*a) * step B
  rw [← Matrix.mul_assoc,f.comm,Matrix.mul_assoc,Matrix.mul_assoc,← pow_succ',← pow_succ]

theorem Reads.support (u : Base A r q π) (v : Base B s q ρ)
    (f : Map A B r s q π ρ X) (g : Reads B q a X Z) :
    Williams.PositiveDelay.Allowed r s Z := by
  apply supported.mp
  rw [g,pow_mul]
  exact (f.support u).comp ((period_support v.labels).pow a)

theorem Reads.product (u : Base A r q π) (f : Iso A B r s q π ρ X W)
    (l : Reads B q a X Z) (t : Reads A q b W Y)
    (e : StableOrder.length I ≤ q*(a+b)) :
    Z*Y = ints A^(q*(a+b)) := by
  apply rat_inj
  rw [rat_mul,l,t,rat_pow]
  change X * step B^(q*a) * (W * step A^(q*b)) = step A^(q*(a+b))
  rw [Matrix.mul_assoc,← Matrix.mul_assoc (step B^_),move f.reverse.comm,
    Matrix.mul_assoc W,← pow_add,← Nat.mul_add,← Matrix.mul_assoc X,f.left,u.hits e]

theorem Reads.later (f : Map A B r s q π ρ X) (g : Reads B q a X Z) (n : ℕ) :
    Reads B q (a+n) X (ints A^(q*n)*Z) := by
  rw [Reads,rat_mul,rat_pow,g]
  change step A ^ (q*n)*(X*step B^(q*a)) = _
  rw [← Matrix.mul_assoc,move f.comm,Matrix.mul_assoc,← pow_add,
    ← Nat.mul_add,Nat.add_comm n]

omit [Fintype I] [DecidableEq I] in
theorem Reads.unique (f : Reads B q a X Z) {T : Matrix I J ℤ} (g : Reads B q a X T) :
    Z = T := rat_inj (f.trans g.symm)

end WilliamsSSE.Paper.Clearing
end
