import Paper.ClearingLemma

/-! # The stable space for every exponent at least the number of states -/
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

def forward (A : Matrix I I ℕ) : Module.End ℚ (I → ℚ) where
  toFun x := x ᵥ* step A
  map_add' := add_vecMul _
  map_smul' := fun c x => smul_vecMul c x _

theorem forward_pow (x : I → ℚ) (n : ℕ) : (forward A ^ n) x = x ᵥ* step A ^ n := by
  induction n with
  | zero => rw [pow_zero,pow_zero,Module.End.one_apply,vecMul_one]
  | succ n ih =>
    rw [pow_succ',Module.End.mul_apply,ih,pow_succ,← vecMul_vecMul]
    rfl

theorem kill (e : Fintype.card I ≤ d) (z : x ᵥ* step A^n=0) :
    x ᵥ* step A^d=0 := by
  have f : Module.finrank ℚ (I → ℚ) ≤ d := by simpa using e
  have g : x ∈ LinearMap.ker (forward A^n) := by rwa [LinearMap.mem_ker,forward_pow]
  have t := Module.End.ker_pow_le_ker_pow_finrank (forward A) n g
  rw [← Module.End.ker_pow_eq_ker_pow_finrank_of_le f,LinearMap.mem_ker,forward_pow] at t
  exact t

theorem Base.kernel_at (u : Base A r q π) (e : Fintype.card I ≤ d) :
    x ᵥ* π = 0 ↔ x ᵥ* step A ^ d = 0 := by
  have h : Fintype.card I ≤ StableOrder.length I := by
    rw [StableOrder.length]
    rcases Nat.eq_zero_or_pos (Fintype.card I) with h|h
    · omega
    · exact (Nat.le_mul_of_pos_left _ h).trans (Nat.le_succ _)
  rw [u.kernel]
  exact ⟨kill e,kill h⟩

theorem Base.fixed_at (u : Base A r q π) (e : Fintype.card I ≤ d) :
    π * step A^d = step A^d := by
  apply Matrix.ext
  intro i j
  have h : (rowOf π i - rowOf 1 i) ᵥ* π = 0 := by
    rw [sub_vecMul,← row_mul,← row_mul,u.fitting.idem,Matrix.one_mul,sub_self]
  have t := (u.kernel_at e).mp h
  rw [sub_vecMul,← row_mul,← row_mul,Matrix.one_mul,sub_eq_zero] at t
  exact congrFun t j

theorem Base.image_at (u : Base A r q π) (e : Fintype.card I ≤ d) :
    Stable π x ↔ ∃ y, y ᵥ* step A ^ d = x := by
  constructor
  · intro h
    obtain ⟨T,g⟩ := u.back
    obtain ⟨m,hm⟩ := Nat.exists_eq_add_of_le (Nat.le_mul_of_pos_left d u.order)
    have p := u.redo g d
    rw [hm,Nat.add_comm d,pow_add,← Matrix.mul_assoc] at p
    exact ⟨x ᵥ* (π*T^d*step A^m),by rw [vecMul_vecMul,p]; exact h⟩
  · rintro ⟨y,rfl⟩
    rw [Stable,vecMul_vecMul,(u.fitting.comm.pow_left d).eq,u.fixed_at e]

end WilliamsSSE.Paper.Clearing
end
