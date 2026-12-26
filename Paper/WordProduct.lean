import Paper.WordBits

/-!
# Binary multiplication by successive shifted summands
-/
set_option autoImplicit false
noncomputable section
namespace SSEID.Circuit
open Rates
open scoped Classical

theorem rem_next (y i : ℕ) :
    y % 2^(i+1) = y % 2^i + if y.testBit i then 2^i else 0 := by
  rw [pow_succ,Nat.testBit_eq_decide_div_mod_eq]
  have h := Nat.mod_add_div (y % (2^i*2)) (2^i)
  rw [Nat.mod_mod_of_dvd _ (dvd_mul_right _ _),Nat.mod_mul_right_div_self] at h
  rw [← h]
  split
  next he => rw [of_decide_eq_true he,mul_one]
  next he =>
    have hy : y / 2^i % 2 = 0 := by
      simp only [decide_eq_true_eq] at he
      omega
    rw [hy,mul_zero]

def partialProd {w : ℕ} (x y : BitVec w) (i : ℕ) :=
  BitVec.ofNat w (x.toNat * (y.toNat % 2^i))

theorem partial_step {w : ℕ} (x y : BitVec w) (i : ℕ) :
    partialProd x y (i+1) = partialProd x y i +
      if y.getLsbD i then BitVec.ofNat w (x.toNat * 2^i) else BitVec.ofNat w 0 := by
  unfold partialProd
  rw [rem_next,Nat.mul_add,BitVec.ofNat_add,BitVec.testBit_toNat]
  split
  · rfl
  · rw [mul_zero]

theorem partial_done {w : ℕ} (x y : BitVec w) :
    partialProd x y w = x * y := by
  rw [partialProd,Nat.mod_eq_of_lt y.isLt,BitVec.ofNat_mul,BitVec.ofNat_toNat,
    BitVec.ofNat_toNat,BitVec.setWidth_eq,BitVec.setWidth_eq]

variable {A : ℕ → Type} {S : Ports A} {w v : ℕ → ℕ}
variable {f g : ∀ n, A n → BitVec (w n)}

theorem Gets.shift (hv : Poly v) (hf : Gets S (bv w) f) (j : ℕ → ℕ) :
    Gets S (bv v) (fun n x => BitVec.ofNat (v n) ((f n x).toNat * 2^(j n))) := by
  apply bits hv
  intro i _
  simp only [BitVec.getLsbD_ofNat,Nat.testBit_mul_two_pow,BitVec.testBit_toNat]
  exact Cheap.gate (· && ·) (Cheap.const _) (Cheap.gate (· && ·) (Cheap.const _)
    (hf.bit (fun n => i n - j n)))

theorem Gets.resize (hv : Poly v) (hf : Gets S (bv w) f) :
    Gets S (bv v) (fun n x => BitVec.ofNat (v n) (f n x).toNat) := by
  simpa only [pow_zero,mul_one] using hf.shift hv (fun _ => 0)

theorem Gets.bvMul (hw : Poly w) (hf : Gets S (bv w) f) (hg : Gets S (bv w) g) :
    Gets S (bv w) (fun n x => f n x * g n x) := by
  let F := fun n i (x : A n) => partialProd (f n x) (g n x) i
  have h0 : Gets S (bv w) (fun n => F n 0) := by
    simp only [F,partialProd,pow_zero,Nat.mod_one,mul_zero]
    exact fixed _
  have he : Gets S (bv w) (fun n => F n (w n)) := by
    apply unroll F hw h0
    intro i _
    simp only [F,partial_step]
    apply bvAdd hw prev
    apply reuse
    exact ite (narrow_bv hw) (hg.bit i).test (hf.shift hw i) (fixed _)
  simpa only [F,partial_done] using he

theorem Gets.bvSub (hw : Poly w) (hf : Gets S (bv w) f) (hg : Gets S (bv w) g) :
    Gets S (bv w) (fun n x => f n x - g n x) := by
  simpa only [BitVec.sub_eq_add_neg] using hf.bvAdd hw (hg.bvNeg hw)

theorem Gets.bvEq (hw : Poly w) (hf : Gets S (bv w) f) (hg : Gets S (bv w) g) :
    Test S (fun n x => f n x = g n x) := by
  apply ((hf.bvLt hw hg).or (hg.bvLt hw hf)).neg.congr
  intro n x
  constructor
  · intro h
    apply BitVec.eq_of_toNat_eq
    omega
  · intro h
    rw [h]
    omega

end SSEID.Circuit
end
