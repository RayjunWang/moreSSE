import Paper.ExplicitReturn
import Paper.ExplicitBudget

/-! # An unchanged run after the prefix test -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Machine.Bit.Explicit
open Polynomial
open ShortLag (digits)
variable {R : Type} {k n m i j s t T x y a b c d h z : ℕ} {P : Polynomial ℕ}
  {M : Device R k} {u v : Point R k}

theorem started (p : Read x T c y) (w : Track M m t (M.start x) v)
    (e : M.step v = none) :
    Track (device M T a) m (t+4*T+2) ((device M T a).start x) (lifted T v) ∧
      (device M T a).step (lifted T v) = none := by
  rw [Nat.add_assoc]
  exact ⟨(resume p (w.left 0)).join (machine_track w),by rw [machine_step,e];rfl⟩

theorem storage (P : Polynomial ℕ) (n : ℕ) :
    2^P.eval n - 1 ≤ 2^(polynomial P).eval n - 1 ∧ 1 ≤ 2^(polynomial P).eval n - 1 := by
  have e : P.eval n ≤ (polynomial P).eval n := by rw [evaluate];omega
  have q : 1 ≤ (polynomial P).eval n := le_trans (by omega) (work_min P n)
  have a := Nat.pow_le_pow_right (by decide : 0 < 2) q
  exact ⟨Nat.sub_le_sub_right (Nat.pow_le_pow_right (by decide) e) _,by omega⟩

def prepare (M : Device R k) (P : Polynomial ℕ) :=
  device M (threshold P) (2^P.eval (threshold P))

end WilliamsSSE.Paper.Machine.Bit.Explicit
end
