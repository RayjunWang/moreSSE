import Paper.CoefficientExponent

/-! # Isolating the final cyclic generator in the enlarged kernel -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Coefficients
open Williams Williams.Restriction Williams.Restriction.Stable
open Williams.Restriction.Truncation Williams.Layer
variable {R S T G J : Type} [CommRing R] [CommRing S] [CommRing T] [Group G] [Group J]
variable {t η a b : R} {i j k l p : ℕ} {α : ℕ × ℕ} {m : ℤ}
variable {f : R →+* S} {g : St R →* G} {u v z : St R}
open Layers
variable {N M D q d n j r s : ℕ} {h : 0 < N}
variable {i k : ℕ} {x : RingAt N}
open Residues
variable {v w : SG.Vector N}
open scoped Fin.CommRing Fin.NatCast

theorem top_vector (j b : ℕ) :
    digit (Nat.succ_pos j) (relator (j+1) b j) (tau (j+1)) = b • axis (j+1) (last j) := by
  funext i
  by_cases t : i.val=j
  · have eq : i=last j := Fin.ext t
    subst i
    rw [Pi.smul_apply,axis_here,nsmul_eq_mul,mul_one]
    exact rel_price (Nat.succ_pos j) b (last j)
  rw [rel_starts _ _ _ i (by omega),((starts_axis (last j)).smul b) i (by dsimp [last];omega)]

theorem top_inv (j b : ℕ) :
    digit (Nat.succ_pos j) (-(relator (j+1) b j)) (tau (j+1)) =
      -digit (Nat.succ_pos j) (relator (j+1) b j) (tau (j+1)) := by
  let h := Nat.succ_pos j
  let y := relator (j+1) b j
  have e : Symbols.plus (tau (j+1)) y (-y)=0 := by
    have g : tau (j+1)*y=0 := by
      unfold y relator
      rw [mul_left_comm,← pow_succ',tau_nil,mul_zero]
    rw [Symbols.plus,g,sub_zero,mul_one,add_neg_cancel]
  have a := digit_plus (tau_good h y) (tau_good h (-y))
  rw [e,digit_zero,eq_comm,add_eq_zero_iff_eq_neg] at a
  exact neg_eq_iff_eq_neg.mp a.symm

theorem binomial_axis (hr : 0 < r) (hp : 0 < p) (u : r*p = j+1)
    (e : p ≤ q*(p-1).factorial) :
    (q*(p-1).factorial).choose p • axis (j+1) (last j) ∈ enlarged (Nat.succ_pos j) q := by
  let h := Nat.succ_pos j
  let m := q*(p-1).factorial
  let t := tau (j+1)
  have d := vanish_difference h (isolate hr hp u e)
  have c : digit h (copies (t^(r-1)) t m) t ∈ enlarged h q := by
    apply (show multiples _ q ≤ enlarged h q from le_sup_right)
    rw [(copies_digit (tau_good h _) m).2]
    exact ⟨(p-1).factorial • digit h (t^(r-1)) t,by rw [← mul_smul]⟩
  have w := (enlarged h q).sub_mem c ((show vanish h q ≤ enlarged h q from le_sup_left) d)
  rw [sub_sub_cancel] at w
  rcases Residues.sign (RingAt (j+1)) (p-1) with a|a
  · rw [a,one_mul] at w
    rw [← top_vector]
    exact w
  have b (x : RingAt (j+1)) : (-1:RingAt (j+1))*x*tau (j+1)^j = -(x*tau (j+1)^j) := by ring
  rw [a,b] at w
  rw [← top_vector]
  apply (enlarged h q).neg_mem_iff.mp
  rw [← top_inv]
  exact w

end WilliamsSSE.Paper.Coefficients
end
