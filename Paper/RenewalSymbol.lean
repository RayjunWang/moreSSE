import Paper.RenewalRoot

/-! # Computing the projected comparison in the actual Steinberg group -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Renewal
open Williams WilliamsSSE.Bridge Polynomial Finset
variable {h k m d i : ℕ} {p : ℕ → ℕ} {f : Z}
open Williams.Restriction Williams.Restriction.Stable Williams.Congruence Matrix
open Williams.Congruence.Slots Williams.Restriction.Truncation
open WilliamsSSE.Rotation
variable {c : Z}

open Williams.Layer
variable {r : RingAt k}

theorem visible (hd : 0 < d) (e : f-X = unitPoly d*c)
    (v : reduce d f = 1) :
    push (reduce d) (leftWord (unitPoly d) (partner d c)) *
      (push (reduce d) (rightLift (X^(d-1)) c))⁻¹ =
      (top (tau d^(d-1)) (tau d))⁻¹ := by
  have nil : tau d^(d-1)*tau d = 0 := by
    rw [← pow_succ,Nat.sub_add_cancel hd,tau_nil]
  have u : reduce d (unitPoly d) = 1 := by
    rw [unitPoly,map_add,map_one,map_pow,show reduce d X = tau d from rfl,tau_nil,add_zero]
  have z : reduce d c = 1-tau d := by
    have y := congrArg (reduce d) e
    rw [map_sub,v,map_mul,u,one_mul] at y
    exact y.symm
  have y : reduce d (partner d c) = 1+tau d^(d-1) := by
    rw [partner,map_add,map_one,map_mul,map_pow,z,mul_sub,mul_one]
    change 1+(tau d^(d-1)-tau d^(d-1)*tau d) = _
    rw [nil,sub_zero]
  have l : push (reduce d) (leftWord (unitPoly d) (partner d c)) =
      leftWord 1 (1+tau d^(d-1)) := by
    simp [leftWord,swap,push_root,u,y]
  rw [l]
  simp only [rightLift,map_mul,push_root,map_neg,map_pow,z]
  exact first_symbol nil

theorem projected {j : ℕ} (w : reduce k f * r = 1) (hj : 0 < j)
    (e : f-X = unitPoly (j+1)*c)
    (v : reduce (j+1) f = 1) (l : j+1 ≤ k) :
    push (downgrade l) ((scalarLift w (Nat.succ_pos j) e).relative (by omega)) =
      (rot (j+1) j)⁻¹ := by
  have y : push (downgrade l) (scalarLift w (Nat.succ_pos j) e).raw =
      (rot (j+1) j)⁻¹ := by
    simp only [Lifts.raw,Congruence.Character.comparison,scalarLift,map_mul,map_inv,
      balance_low w l v,push_reduce,inv_one,one_mul,mul_one]
    rw [visible (Nat.succ_pos j) e v,rot_top j hj]
    rfl
  rw [Lifts.relative,strip_downgrade l (Nat.succ_pos _),y,strip,map_inv,
    (rot_relative (j+1) j (Nat.succ_pos _)).2,inv_one,map_one,inv_one,mul_one]

end WilliamsSSE.Paper.Renewal
end
