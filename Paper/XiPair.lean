import Paper.XiPower

/-! # The two companion presentations on a simple scalar factor -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.LatticeCharacter
open Module LinearMap Polynomial
variable {K M H : Type} [Field K] [AddCommGroup M] [AddCommGroup H]
  {n m k N : ℕ} {v : SG.Vector N} {s : System M k} {r : System H k}
variable [Module K M] {u : End K M} {E : Type} [Field E] [Algebra K E]

theorem injective_power {A : End ℤ M} (h : Function.Injective A)
    (k : ℕ) : Function.Injective (A^k) := by
  induction k with
  | zero => rw [pow_zero];exact Function.injective_id
  | succ k ih => rw [pow_succ'];exact h.comp ih

theorem System.up_inj (p : Function.Injective s.A) : Function.Injective s.U := by
  intro x y e
  apply injective_power p k
  rw [← s.left,Module.End.mul_apply,Module.End.mul_apply,e]

theorem System.down_inj (p : Function.Injective s.A) : Function.Injective s.V := by
  intro x y e
  apply injective_power p k
  rw [← s.right,Module.End.mul_apply,Module.End.mul_apply,e]

theorem scalar_clock {α : K} (o : ∀ x, s.A x=α • x) (n : ℕ) (x : M) :
    (s.A^n) x=α^n • x := by
  induction n with
  | zero => rw [pow_zero,pow_zero,one_smul];rfl
  | succ n ih => rw [pow_succ',pow_succ',Module.End.mul_apply,o,ih,mul_smul]

theorem Measured.simple_scalar [FiniteDimensional K M] [Nontrivial M] [NumberField K]
    [Module.IsTorsionFree ℤ M]
    {α : K} {w : End K M} (hn : 0<N)
    (p : Measured s N v) (z : α≠0) (g : IsIntegral ℤ α)
    (o : ∀ x, s.A x=α • x) (y : ∀ x, s.U x=u x) (r : ∀ x, s.V x=w x)
    (l : NoSubspace u) (d : NoSubspace w) :
    Allowed α (LinearMap.det u) ∧ v=xi N α (LinearMap.det u) := by
  have i : Function.Injective s.A := fun x y e => smul_right_injective M z
    ((o x).symm.trans (e.trans (o y)))
  have j := p.integral
  have a := l.based (integral_lift j.2.1 y)
  have b := d.based (integral_lift j.2.2 r)
  have e : u*w=α^k • (1 : End K M) := by
    apply LinearMap.ext
    intro x
    rw [Module.End.mul_apply,← y,← r,← Module.End.mul_apply,s.right,scalar_clock o]
    rfl
  apply p.on_based hn z g o y (System.up_inj i) a b.integral (n:=k*finrank K M)
  rw [← map_mul,e,LinearMap.det_smul,map_one,mul_one,pow_mul]

end WilliamsSSE.Paper.LatticeCharacter
end
