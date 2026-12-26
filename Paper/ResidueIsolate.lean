import Paper.ResidueBinomial

/-! # Removing all lower coefficients simultaneously -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Residues
open Williams Williams.Restriction Williams.Restriction.Stable Williams.Restriction.Truncation
open Williams.Layer Symbols Layers Matrix Finset
open scoped Fin.CommRing Fin.NatCast
variable {N d m n j p q k s r : ℕ} {R : Type} [CommRing R]
    {x y z t a b : RingAt N} {h : 0 < N}

theorem initial {v : ℕ} (z : 0 < v) (u : q*v ∣ m) : q ∣ m.choose v := by
  obtain ⟨j,rfl⟩ := u
  rw [mul_right_comm,Nat.choose_mul_right z.ne']
  exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _

theorem lower_choose (z : j+1 < p) (q : ℕ) : q ∣ (q*(p-1).factorial).choose (j+1) :=
  initial (by omega) (Nat.mul_dvd_mul_left q (Nat.dvd_factorial (by omega) (by omega)))

theorem discard (hr : 0 < r) (u : r*p = d+1) (q : ℕ) (e : j ≠ p-1) :
    (q:RingAt (d+1)) ∣ item (tau (d+1)) r (q*(p-1).factorial) j := by
  have hp : 0 < p := Nat.pos_of_ne_zero (fun v => by rw [v,mul_zero] at u;omega)
  unfold item
  rcases lt_or_gt_of_ne e with c|c
  · have z : (q:RingAt (d+1)) ∣ ↑((q*(p-1).factorial).choose (j+1)) :=
      map_dvd (Nat.castRingHom _) (lower_choose (by omega) q)
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right z _) _
  have z := Nat.mul_lt_mul_of_pos_left (show p < j+1 by omega) hr
  rw [pow_eq_zero_of_le (show d+1 ≤ r*(j+1)-1 by omega) (tau_nil (d+1)),mul_zero]
  exact dvd_zero _

theorem isolate (hr : 0 < r) (hp : 0 < p) (u : r*p = d+1) (e : p ≤ q*(p-1).factorial) :
    let m := q*(p-1).factorial
    (q:RingAt (d+1)) ∣ copies (tau (d+1)^(r-1)) (tau (d+1)) m -
      ((-1:RingAt (d+1))^(p-1) * (m.choose p:RingAt (d+1))) * tau (d+1)^d := by
  intro m
  have h : p-1 ∈ range m := mem_range.mpr (by unfold m;omega)
  have z : item (tau (d+1)) r m (p-1) =
      ((-1:RingAt (d+1))^(p-1) * (m.choose p:RingAt (d+1))) * tau (d+1)^d := by
    rw [item,Nat.sub_add_cancel hp,u,Nat.add_sub_cancel]
  rw [expansion hr,← z,← Finset.sum_erase_add _ _ h,add_sub_cancel_right]
  exact Finset.dvd_sum fun j w => discard hr u q (Finset.mem_erase.mp w).1

end WilliamsSSE.Paper.Residues
end
