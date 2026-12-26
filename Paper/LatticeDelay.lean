import Paper.LatticeIndependent

/-! # Clearing a commuting action and its inverse at a common time -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.LatticeCharacter
open Module Matrix LinearMap
variable {M H T E : Type} [AddCommGroup M] [AddCommGroup H] [AddCommGroup T] [AddCommGroup E]
  {n m k N l : ℕ}
variable {a : System M k} {b : System H k} {c : System T k}
  {f : M →ₗ[ℤ] H} {g : H →ₗ[ℤ] T}

def System.tick (a : System M k) : System M 1 where
  A := a.A
  U := a.A
  V := 1
  comm := rfl
  rev := by simp
  left := by simp
  right := by simp

def System.bump (a : System M k) : System M (k+1) where
  A := a.A
  U := a.U
  V := a.A*a.V
  comm := a.comm
  rev := by rw [mul_assoc,a.rev]
  left := by rw [mul_assoc,a.left,pow_succ']
  right := by rw [← mul_assoc,← a.comm,mul_assoc,a.right,pow_succ']

def System.scale (a : System M k) (i : ℕ) : System M (k+i+i) where
  A := a.A
  U := a.A^i*a.U
  V := a.A^i*a.V
  comm := by rw [← mul_assoc,← pow_succ',mul_assoc,← a.comm,← mul_assoc,← pow_succ]
  rev := by rw [← mul_assoc,← pow_succ',mul_assoc,← a.rev,← mul_assoc,← pow_succ]
  left := by
    have p : Commute a.A a.V := a.rev
    rw [mul_assoc,← mul_assoc a.V,← (p.pow_left i).eq,mul_assoc (a.A^i) _ a.U,
      a.left,← pow_add,← pow_add]
    congr 1
    omega
  right := by
    have p : Commute a.A a.U := a.comm
    rw [mul_assoc,← mul_assoc a.U,← (p.pow_left i).eq,mul_assoc (a.A^i) _ a.V,
      a.right,← pow_add,← pow_add]
    congr 1
    omega

theorem Carries.tick (h : Carries a b f) : Carries a.tick b.tick f :=
  ⟨h.time,h.time,fun _ => rfl⟩

theorem Carries.bump (h : Carries a b f) : Carries a.bump b.bump f :=
  ⟨h.time,h.up,fun x => (h.time _).trans (congrArg b.A (h.down x))⟩

theorem Carries.scale (h : Carries a b f) (i : ℕ) : Carries (a.scale i) (b.scale i) f :=
  ⟨h.time,fun x => (power_along h.time i _).trans (congrArg (b.A^i) (h.up x)),
    fun x => (power_along h.time i _).trans (congrArg (b.A^i) (h.down x))⟩

end WilliamsSSE.Paper.LatticeCharacter
end
