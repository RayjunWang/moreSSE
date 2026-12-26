import Paper.PartnerCount

/-! # An elementary orientation test for an integral stationary equivalence -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Orientation
open Williams Williams.Components Williams.PositiveDelay WilliamsSSE.Bridge
open Matrix Polynomial
variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  {A : Matrix I I ℕ} {B : Matrix J J ℕ} {a b k l m n q : ℕ}
  {M : Type} [AddCommGroup M] [Module Z M] {g : I → M} {f : J → M} {x : M}

theorem bright (h : ∀ i j, (A^n) i j ≠ 0) : Bright (ints A ^ n) := by
  rw [← ints_pow]
  intro i j
  simp [Nat.pos_of_ne_zero (h i j)]

theorem iterate {R : Matrix I I ℤ} (p : Bright R) (l : 0 < n) : Bright (R^n) := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero l.ne'
  exact p.pow n

theorem common (ha : PrimitiveGraph A) (hb : PrimitiveGraph B) :
    ∃ q : ℕ, 0 < q ∧ Bright (ints A ^ q) ∧ Bright (ints B ^ q) := by
  obtain ⟨_,p,hp,a⟩ := ha
  obtain ⟨_,r,hr,b⟩ := hb
  exact ⟨p*r,Nat.mul_pos hp hr,by rw [pow_mul]; exact iterate (bright a) hr,
    by rw [Nat.mul_comm p,pow_mul]; exact iterate (bright b) hp⟩

variable {U : Matrix I J ℤ} {V : Matrix J I ℤ}

theorem polarity (ha : PrimitiveGraph A) (hb : PrimitiveGraph B)
    (e : ints A * U = U * ints B) (p : U*V = ints A ^ k) (t : V*U = ints B ^ k) :
    Plus (ints A) U ∨ Plus (ints A) (-U) := by
  obtain ⟨q,hq,u,v⟩ := common ha hb
  let j := (q-1)*k
  have l : j+k = q*k := by unfold j; rw [← Nat.succ_mul,show (q-1).succ=q by omega]
  have d : U*(ints B^j * V) = (ints A^q)^k := by
    rw [← Matrix.mul_assoc,← intertwine e,Matrix.mul_assoc,p,← pow_add,l,pow_mul]
  have r : ints B^j * V * U = (ints B^q)^k := by
    rw [Matrix.mul_assoc,t,← pow_add,l,pow_mul]
  rcases signs u v (intertwine e q) d r with ⟨i,x⟩|⟨i,x⟩
  · exact Or.inl ⟨q*i,by rw [pow_mul];exact x⟩
  exact Or.inr ⟨q*i,by rw [pow_mul];exact x⟩

end WilliamsSSE.Paper.Orientation
end
