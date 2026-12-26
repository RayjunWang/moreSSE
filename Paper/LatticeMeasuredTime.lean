import Paper.LatticeMeasure

/-! # Correcting a measured value by the common delay -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.LatticeCharacter
open Module Matrix LinearMap
variable {M H T E : Type} [AddCommGroup M] [AddCommGroup H] [AddCommGroup T] [AddCommGroup E]
  {n m k N l : ℕ}
variable {a : System M k} {b : System H k} {c : System T k}
  {f : M →ₗ[ℤ] H} {g : H →ₗ[ℤ] T}
variable {v w x y : SG.Vector N}

section
variable [Module.Free ℤ M] [Module.Finite ℤ M]

theorem theta_power (N : ℕ) (A : End ℤ M) (i : ℕ) :
    theta N A (A^i) = i • theta N A A := by
  induction i with
  | zero => rw [pow_zero,theta_one,zero_smul]
  | succ i ih =>
    have t : Commute A (A^i) := (Commute.refl A).pow_right i
    rw [pow_succ,theta_mul N t.eq (by rw [one_mul] : (1 : End ℤ M)*A^i=A^i)
      rfl (by rw [one_mul,pow_one] : (1 : End ℤ M)*A=A^1),ih,succ_nsmul]

theorem System.scale_value (a : System M k) (N i : ℕ) :
    (a.scale i).character N = a.character N + i • a.tick.character N := by
  have t : Commute a.A (a.A^i) := (Commute.refl a.A).pow_right i
  change theta N a.A (a.A^i*a.U) = theta N a.A a.U + i • theta N a.A a.A
  rw [theta_mul N t.eq (by rw [one_mul] : (1 : End ℤ M)*a.A^i=a.A^i) a.comm a.left,
    theta_power,add_comm]

end

theorem Measured.scale (h : Measured a N v) (t : Measured a.tick N w)
    (hn : 0 < N) (i : ℕ) : Measured (a.scale i) N (v+i • w) := by
  obtain @⟨L,_,_,_,b,f,q,e,z⟩ := h
  have m : Measured a.tick N (b.tick.character N) := .via q.tick e z
  rw [Measured.unique hn t m,← System.scale_value]
  exact .via (q.scale _) e z

theorem Measured.scale_twice (h : Measured (a.scale n) N v) (t : Measured a.tick N w)
    (hn : 0 < N) (i : ℕ) : Measured (a.scale (n+i)) N (v+i • w) := by
  refine (h.scale t hn i).change (by omega) rfl ?_ ?_
  · change a.A^i*(a.A^n*a.U)=a.A^(n+i)*a.U
    rw [← mul_assoc,← pow_add,add_comm]
  change a.A^i*(a.A^n*a.V)=a.A^(n+i)*a.V
  rw [← mul_assoc,← pow_add,add_comm]

end WilliamsSSE.Paper.LatticeCharacter
end
