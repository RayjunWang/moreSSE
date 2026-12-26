import Paper.ResidueDrop

/-! # A scalar multiple of the final Dennis–Stein basis vector -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Residues
open Williams Williams.Restriction Williams.Restriction.Stable Williams.Restriction.Truncation
open Williams.Layer Symbols Layers Matrix Finset
open scoped Fin.CommRing Fin.NatCast
variable {N d m n j p q k s r : ℕ} {R : Type} [CommRing R]
    {x y z t a b : RingAt N} {h : 0 < N}

theorem basis (h : 0 < N) (j : ℕ) (g : 0 < j) :
    digit h (tau N ^ j) (tau N) = SG.rotation N (j+1) 1 := by
  have w : (1-tau N ^ j * tau N) * geometric (tau N * tau N ^ j) N=1 := by
    rw [mul_comm (tau N ^ j),geometric_one,mul_pow,tau_nil,zero_mul,sub_zero]
  apply ext (h:=h)
  rw [read (tau_good h _) w,symbol_basis h j g]

theorem linear (x y : R) (h : x*y=0) (q : ℕ) : copies x y q=(q:R)*x := by
  induction q with
  | zero => simp [copies]
  | succ q ih =>
    rw [copies,plus,ih,show y*((q:R)*x)=(q:R)*(x*y) by ring,h,Nat.cast_succ]
    ring

abbrev last (j : ℕ) : Fin (j+1) := ⟨j,Nat.lt_succ_self j⟩

theorem top (g : 0 < j) (a : ℕ) :
    digit (Nat.succ_pos j) ((a:RingAt (j+1))*tau (j+1)^j) (tau (j+1)) (last j) =
      (a : Fin (j+1)) := by
  let h := Nat.succ_pos j
  have z := (copies_digit (tau_good h (tau (j+1)^j)) a).2
  rw [linear _ _ (by rw [← pow_succ,tau_nil]),basis h j g] at z
  rw [z,Pi.smul_apply]
  simp [last,SG.rotation,SG.transfer]

theorem top_neg (g : 0 < j) (a : ℕ) :
    digit (Nat.succ_pos j) (-((a:RingAt (j+1))*tau (j+1)^j)) (tau (j+1)) (last j) =
      -(a : Fin (j+1)) := by
  let x : RingAt (j+1) := (a:RingAt (j+1))*tau (j+1)^j
  have e : plus (tau (j+1)) x (-x) = 0 := by
    have z : tau (j+1)*x=0 := by
      dsimp [x]
      rw [mul_left_comm,← pow_succ',tau_nil,mul_zero]
    simp [plus,z]
  have t := digit_plus (tau_good (Nat.succ_pos j) x) (tau_good _ (-x))
  rw [e,digit_zero,eq_comm,add_eq_zero_iff_neg_eq] at t
  rw [← t,Pi.neg_apply,top g a]

end WilliamsSSE.Paper.Residues
end
