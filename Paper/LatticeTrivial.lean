import Paper.LatticeMeasuredSplit

/-! # The character on identity actions and on the stationary clock -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.LatticeCharacter
open Module Matrix LinearMap
variable {M H T E : Type} [AddCommGroup M] [AddCommGroup H] [AddCommGroup T] [AddCommGroup E]
  {n m k N l : ℕ}
variable {a : System M k} {b : System H k} {c : System T k}
  {f : M →ₗ[ℤ] H} {g : H →ₗ[ℤ] T}
variable {v w x y : SG.Vector N}

theorem Measured.power (hn : 0 < N) (m : Measured a N v) (t : Measured a.tick N w)
    (e : a.U=a.A^n) : v=n • w := by
  obtain @⟨L,_,_,_,b,f,q,x,z⟩ := m
  have g : b.U=b.A^n := by
    apply LinearMap.ext
    intro i
    apply x
    rw [q.up,e,power_along q.time]
  have r : Measured a.tick N (b.tick.character N) := .via q.tick x z
  rw [Measured.unique hn t r]
  change theta N b.A b.U=n • theta N b.A b.A
  rw [g,theta_power]

theorem Delayed.identity (hn : 0 < N) (p : Delayed a N v) (q : a.U=1) : v=0 := by
  obtain ⟨i,t,m,h⟩ := p
  have j := h.power hn (n:=i) m (by change a.A^i*a.U=a.A^i;rw [q,mul_one])
  exact add_right_cancel (j.trans (zero_add _).symm)

theorem Delayed.time (hn : 0 < N) (p : Delayed a N v) (q : a.U=a.A)
    (t : Measured a.tick N w) : v=w := by
  obtain ⟨i,s,m,h⟩ := p
  obtain rfl := Measured.unique hn m t
  have j := h.power hn (n:=i+1) m (by change a.A^i*a.U=a.A^(i+1);rw [q,pow_succ])
  rw [succ_nsmul,add_comm (i • s)] at j
  exact add_right_cancel j

theorem difference (a : System M k) : Carries a a (a.U-1) := by
  have eq (x : End ℤ M) (t : a.U*x=x*a.U) (y : M) :
      (a.U-1) (x y)=x ((a.U-1) y) := by
    rw [← Module.End.mul_apply,← Module.End.mul_apply,sub_mul,mul_sub,t,one_mul,mul_one]
  exact ⟨eq _ a.comm.symm, eq _ rfl,eq _ (a.right.trans a.left.symm)⟩

end WilliamsSSE.Paper.LatticeCharacter
end
