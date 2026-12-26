import Paper.ResidueIsolate

/-! # The surviving coefficient must vanish in the terminal coordinate -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Residues
open Williams Williams.Restriction Williams.Restriction.Stable Williams.Restriction.Truncation
open Williams.Layer Symbols Layers Matrix Finset
open scoped Fin.CommRing Fin.NatCast
variable {N d m n j p q k s r : ℕ} {R : Type} [CommRing R]
    {x y z t a b : RingAt N} {h : 0 < N}

theorem Terminal.same (u : Terminal j q) {x z : RingAt (j+1)} (e : (q:RingAt (j+1)) ∣ z-x) :
    digit (Nat.succ_pos j) z (tau (j+1)) (last j) =
      digit (Nat.succ_pos j) x (tau (j+1)) (last j) := by
  have c := digit_difference (tau_good (Nat.succ_pos j) x) (tau_good _ z)
  have y := congrFun c (last j)
  rw [Pi.sub_apply,u _ (dvd_mul_of_dvd_right e _),sub_eq_zero] at y
  exact y

theorem sign (R : Type) [CommRing R] (p : ℕ) : (-1:R)^p=1 ∨ (-1:R)^p= -1 := by
  induction p with
  | zero => simp
  | succ p ih =>
    rw [pow_succ]
    rcases ih with h|h <;> simp [h]

theorem Terminal.forces (u : Terminal j q) (g : 0 < j) (hr : 0 < r)
    (hp : 0 < p) (w : r*p=j+1) (e : p ≤ q*(p-1).factorial) :
    j+1 ∣ (q*(p-1).factorial).choose p := by
  let m := q*(p-1).factorial
  have f := u.same (isolate hr hp w e)
  have t : j+1 ∣ m := dvd_mul_of_dvd_left (u.base g) _
  have z := (copies_digit (tau_good (Nat.succ_pos j) (tau (j+1)^(r-1))) m).2
  have y : (m : Fin (j+1)) = 0 := Fin.natCast_eq_zero.mpr t
  rw [z,Pi.smul_apply,nsmul_eq_mul,y,zero_mul] at f
  rcases sign (RingAt (j+1)) (p-1) with a|a
  · rw [a,one_mul,top g] at f
    exact Fin.natCast_eq_zero.mp f.symm
  have n (y : RingAt (j+1)) : (-1:RingAt (j+1)) * y * tau (j+1)^j = -(y*tau (j+1)^j) := by ring
  rw [a,n,top_neg g,eq_comm,neg_eq_zero] at f
  exact Fin.natCast_eq_zero.mp f

end WilliamsSSE.Paper.Residues
end
