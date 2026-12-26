import Paper.ClearingFitting

/-! # Stable representatives of stationary rows -/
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

/-- The equation v A^j = x π defines the representative on the stable space,
without calling a total matrix inverse on the transient part. -/
def Rep (A : Matrix I I ℕ) (π : Matrix I I ℚ) (x : I → ℚ) (j : ℕ) (v : I → ℚ) : Prop :=
  Stable π v ∧ v ᵥ* step A^j = x ᵥ* π

theorem Base.cancel (u : Base A r q π) (p : Stable π v) (l : Stable π w)
    (e : v ᵥ* step A^j = w ᵥ* step A^j) : v = w := by
  have t : (v-w) ᵥ* step A^j = 0 := by rw [sub_vecMul,e,sub_self]
  have a := kill (Nat.le_max_right j (Fintype.card I)) t
  have b := (u.kernel_at (Nat.le_max_right j (Fintype.card I))).mpr a
  rw [sub_vecMul,show v ᵥ* π=v from p,show w ᵥ* π=w from l,sub_eq_zero] at b
  exact b

theorem Base.rep (u : Base A r q π) (x : I → ℚ) (j : ℕ) :
    ∃! v, Rep A π x j v := by
  obtain ⟨T,g⟩ := u.back
  obtain ⟨m,e⟩ := Nat.exists_eq_add_of_le (Nat.le_mul_of_pos_left j u.order)
  have a := u.redo g j
  rw [e,Nat.add_comm j,pow_add] at a
  let v := (x ᵥ* (π*T^j*step A^m)) ᵥ* π
  have p : Stable π v := by unfold Stable v; rw [vecMul_vecMul,u.fitting.idem]
  have l : v ᵥ* step A^j = x ᵥ* π := by
    unfold v
    rw [vecMul_vecMul,← (u.fitting.comm.pow_left j).eq,vecMul_vecMul,
      ← Matrix.mul_assoc,Matrix.mul_assoc (π*T^j),a,u.fitting.idem]
  exact ⟨v,⟨p,l⟩,fun w h => u.cancel h.1 p (h.2.trans l.symm)⟩

theorem Rep.advance (u : Base A r q π) (p : Rep A π x j v)
    (e : Fintype.card I ≤ n) : v ᵥ* step A^(j+n) = x ᵥ* step A^n := by
  rw [pow_add,← vecMul_vecMul,p.2,vecMul_vecMul,u.fixed_at e]

theorem Rep.group (u : Base A r q π) (p : Rep A π x j v) (l : Integral x) :
    GroupRow A q π v := by
  have h : Integral (v ᵥ* step A^(j+Fintype.card I)) := by
    rw [p.advance u le_rfl,step,← rat_pow]
    exact l.mul _
  exact ⟨p.1,_,h.later (Nat.le_mul_of_pos_left _ u.order)⟩

end WilliamsSSE.Paper.Clearing
end
