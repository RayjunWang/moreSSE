import Paper.ClearingStationary

/-! # An order-preserving inverse for one full period on the stable image -/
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

open StableOrder

structure Back (A : Matrix I I ℕ) (r : I → P) (q : ℕ) (π T : Matrix I I ℚ) : Prop where
  support : Supports r r T
  comm : Commute (step A) T
  fst : step A^q * T = π
  snd : T * step A^q = π
  fix : π*T=T
  fixed : T*π=T

theorem Base.back (u : Base A r q π) : ∃ T, Back A r q π T := by
  obtain ⟨p,g,rfl⟩ := u.witness
  let t := period u.labels.fills.supp
  obtain ⟨c,hc⟩ := g.range
  let z := t^(Fintype.card I * Fintype.card I)*c*p
  have m : t*z=p := by
    unfold z
    rw [← mul_assoc,← mul_assoc,← pow_succ']
    have v : t^(Fintype.card I * Fintype.card I+1)*c=p := hc.symm
    rw [v,g.fixed]
  have n : z*t=p := (g.time z).symm.eq.trans m
  have l : z*p=z := by unfold z; rw [mul_assoc,g.fixed]
  have f : p*z=z := (g.central z).eq.trans l
  refine ⟨z.val,z.property.2,z.property.1,?_,?_,?_,?_⟩
  · have a := congrArg Subtype.val m
    rw [Subalgebra.coe_mul,show t.val = step A^q from period_val _] at a
    exact a
  · have a := congrArg Subtype.val n
    rw [Subalgebra.coe_mul,show t.val = step A^q from period_val _] at a
    exact a
  · exact congrArg Subtype.val f
  · exact congrArg Subtype.val l

variable {T : Matrix I I ℚ}

theorem Base.undo (u : Base A r q π) (g : Back A r q π T) (n : ℕ) :
    π*step A^(q*n)*T^n = π := by
  have e := ((g.comm.pow_left q).mul_pow n).symm
  rw [pow_mul,Matrix.mul_assoc,e,g.fst]
  clear e
  induction n with
  | zero => rw [pow_zero,mul_one]
  | succ n ih => rw [pow_succ,← Matrix.mul_assoc,ih,u.fitting.idem]

theorem Base.redo (u : Base A r q π) (g : Back A r q π T) (n : ℕ) :
    π*T^n*step A^(q*n) = π := by
  rw [Matrix.mul_assoc,← ((g.comm.pow_left _).pow_right _).eq,
    ← Matrix.mul_assoc,u.undo g]

theorem Base.kernel (u : Base A r q π) :
    x ᵥ* π = 0 ↔ x ᵥ* step A ^ StableOrder.length I = 0 := by
  constructor
  · intro e
    rw [← u.fitting.fixed,← vecMul_vecMul,e,zero_vecMul]
  · intro h
    obtain ⟨T,g⟩ := u.back
    have j := u.undo g (StableOrder.length I)
    have a := Nat.le_mul_of_pos_left (StableOrder.length I) u.order
    rw [u.hits a] at j
    obtain ⟨m,e⟩ := Nat.exists_eq_add_of_le a
    rw [← j,e,pow_add,← vecMul_vecMul,← vecMul_vecMul,h,zero_vecMul,zero_vecMul]

end WilliamsSSE.Paper.Clearing
end
