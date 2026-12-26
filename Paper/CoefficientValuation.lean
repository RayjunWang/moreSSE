import Paper.CoefficientIsolate
import Mathlib.GroupTheory.OrderOfElement

/-! # One fewer prime factor at every prime -/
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

theorem extract (a : 0 < q) (pr : p.Prime) (d : p ∣ q)
    (u : p^k ∣ (q*(p-1).factorial).choose p) : p^k ∣ dropPrimes q := by
  let m := q*(p-1).factorial
  have b : 0 < m := Nat.mul_pos a (Nat.factorial_pos _)
  have f : p ∣ m := dvd_mul_of_dvd_left d _
  have v : p-1 < p := by have := pr.pos;omega
  have h := Nat.add_one_mul_choose_eq (m-1) (p-1)
  rw [Nat.sub_add_cancel b,Nat.sub_add_cancel pr.pos] at h
  have t := Nat.mul_dvd_mul_right u p
  change p^k*p ∣ m.choose p * p at t
  rw [← h,← pow_succ] at t
  have c := pr.coprime_iff_not_dvd.mpr (Residues.binomial pr f b v)
  have w := pr.coprime_iff_not_dvd.mpr (Residues.factorial pr v)
  have y := (c.pow_left _).dvd_of_dvd_mul_right t
  exact ((prime_drop a pr).mp ((w.pow_left _).dvd_of_dvd_mul_right y)).2

theorem order_test (H : AddSubgroup (SG.Vector N)) (v : SG.Vector N) (m : ℕ) :
    addOrderOf (QuotientAddGroup.mk' H v) ∣ m ↔ m • v ∈ H := by
  rw [addOrderOf_dvd_iff_nsmul_eq_zero,← map_nsmul]
  exact QuotientAddGroup.eq_zero_iff _

theorem order_axis (j : ℕ) : (j+1) • axis (j+1) (last j) = 0 := by
  funext i
  by_cases z : i=last j
  · subst i
    rw [Pi.smul_apply,axis_here,nsmul_eq_mul,Fin.natCast_eq_zero.mpr
      (show (last j).val+1 ∣ j+1 from dvd_refl _),zero_mul]
    rfl
  rw [Pi.smul_apply,axis,Pi.single_eq_of_ne z,smul_zero]
  rfl

theorem last_price (j : ℕ) (g : 0 < q) :
    dropPrimes q • axis (j+1) (last j) ∈ enlarged (Nat.succ_pos j) q := by
  let H := enlarged (Nat.succ_pos j) q
  let x := axis (j+1) (last j)
  rw [← order_test,Nat.dvd_iff_prime_pow_dvd_dvd]
  intro p k pr e
  by_cases t : k=0
  · simp [t]
  have a : p ∣ addOrderOf (QuotientAddGroup.mk' H x) := (dvd_pow_self p t).trans e
  have d : p ∣ q := a.trans ((order_test H x q).mpr
    ((show multiples _ q ≤ H from le_sup_right) (mul_member _ _ x)))
  have f : p ∣ j+1 := a.trans ((order_test H x _).mpr
    (by rw [show (j+1) • x=0 from order_axis j];exact H.zero_mem))
  obtain ⟨r,u⟩ := f
  have y : p ≤ q*(p-1).factorial := (Nat.le_of_dvd g d).trans
    (Nat.le_mul_of_pos_right _ (Nat.factorial_pos _))
  apply extract g pr d
  exact e.trans ((order_test H x _).mpr (binomial_axis
    (show 0 < r by by_contra! h;rw [show r=0 by omega,mul_zero] at u;omega)
    pr.pos ((mul_comm ..).trans u.symm) y))

end WilliamsSSE.Paper.Coefficients
end
