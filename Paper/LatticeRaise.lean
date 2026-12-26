import Paper.XiKernel

/-! # Changing the lag without changing the operator measured -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.LatticeCharacter
open Module Matrix LinearMap
variable {M H T E : Type} [AddCommGroup M] [AddCommGroup H] [AddCommGroup T] [AddCommGroup E]
  {n m k N l : ℕ}
variable {a : System M k} {b : System H k} {c : System T k}
  {f : M →ₗ[ℤ] H} {g : H →ₗ[ℤ] T}
variable {v w x y : SG.Vector N}

def System.later (a : System M k) (n : ℕ) : System M (n+k) where
  A := a.A
  U := a.U
  V := a.A^n*a.V
  comm := a.comm
  rev := by rw [← mul_assoc,← pow_succ',pow_succ,mul_assoc,a.rev,mul_assoc]
  left := by rw [mul_assoc,a.left,pow_add]
  right := by
    have t : Commute a.A a.U := a.comm
    rw [← mul_assoc,← (t.pow_left n).eq,mul_assoc,a.right,pow_add]

theorem Carries.later (h : Carries a b f) (n : ℕ) : Carries (a.later n) (b.later n) f where
  time := h.time
  up := h.up
  down x := by
    change f ((a.A^n) (a.V x))=(b.A^n) (b.V (f x))
    rw [power_along h.time,h.down]

theorem System.same [Module.Free ℤ M] [Module.Finite ℤ M] {s : System M n}
    (N : ℕ) (p : s.A=a.A) (q : s.U=a.U) : s.character N=a.character N := by
  rw [System.character,System.character,p,q]

theorem Measured.later (h : Measured a N v) (n : ℕ) : Measured (a.later n) N v := by
  obtain @⟨L,_,_,_,b,f,q,e,z⟩ := h
  rw [← System.same (s:=b.later n) (a:=b) N rfl rfl]
  exact .via (q.later n) e z

def System.atLag (a : System M k) (p : k=n) : System M n where
  A := a.A
  U := a.U
  V := a.V
  comm := a.comm
  rev := a.rev
  left := by rw [← p,a.left]
  right := by rw [← p,a.right]

theorem Measured.reading [Module.Free ℤ M] [Module.Finite ℤ M] {b : System H n}
    (hn : 0<N) (r : Measured b N v) (t : Function.Injective f) (e : Full f)
    (p : ∀ x, f (a.A x)=b.A (f x)) (q : ∀ x, f (a.U x)=b.U (f x))
    (h : Function.Injective b.U) : v=a.character N := by
  let c := (a.later n).atLag (Nat.add_comm n k)
  have u : Carries c (b.later k) f := .of_cancel p q h
  exact (Measured.unique hn (r.later k) (w:=c.character N) (.via u t e)).trans
    (System.same N rfl rfl)

end WilliamsSSE.Paper.LatticeCharacter
end
