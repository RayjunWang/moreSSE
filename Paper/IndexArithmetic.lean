import Paper.ResidueBits

/-!
# A binary long division circuit for the enrollment index

The running remainder is below the menu size. One additional bit
suffices for the next double and the incoming bit.
-/
set_option autoImplicit false
noncomputable section
namespace SSEID.Circuit
open Rates
open scoped Classical
variable {A : ℕ → Type} {w : ℕ → ℕ} {S : Ports A} {f g : ∀ n, A n → ℕ}

theorem Gets.eqNat (hw : Poly w) (h : Gets S (num w) f) (k : Gets S (num w) g)
    (hf : ∀ n x, f n x < 2^(w n)) (hg : ∀ n x, g n x < 2^(w n)) :
    Test S (fun n x => f n x = g n x) := by
  apply ((h.nlt hw k hf hg).or (k.nlt hw h hg hf)).neg.congr
  intro n x
  omega

theorem Gets.nsub (hw : Poly w) (h : Gets S (num w) f) (k : Gets S (num w) g)
    (hf : ∀ n x, f n x < 2^(w n)) (hg : ∀ n x, g n x < 2^(w n)) :
    Gets S (num w) (fun n x => f n x - g n x) := by
  apply via_iff.mpr
  apply (ite (narrow_bv hw) (h.nlt hw k hf hg) (fixed (fun n => BitVec.ofNat (w n) 0))
    (h.toBV.bvSub hw k.toBV)).congr
  intro n x
  by_cases he : f n x < g n x
  · rw [if_pos he,Nat.sub_eq_zero_of_le he.le]
  · rw [if_neg he,BitVec.ofNat_sub_ofNat_of_le _ _ (hg n x) (le_of_not_gt he)]

theorem Gets.bitNat (h : Gets S (num w) f)
    (hf : ∀ n x, f n x < 2^(w n)) (i : ℕ → ℕ) :
    Cheap S (fun n x => (f n x).testBit (i n)) := by
  apply (h.toBV.bit i).congr
  intro n x
  rw [← BitVec.testBit_toNat,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (hf n x)]

def top (x k i : ℕ) := x / 2^(k-i)
def doubleIn (x k m i : ℕ) :=
  2*(top x k i % m) + if x.testBit (k-(i+1)) then 1 else 0

theorem double_width (x k m i : ℕ) (hm : 0 < m) : doubleIn x k m i < 2*m := by
  unfold doubleIn
  have h := Nat.mod_lt (top x k i) hm
  split <;> omega

theorem top_next (x k i : ℕ) (hi : i < k) :
    top x k (i+1) = 2*top x k i + if x.testBit (k-(i+1)) then 1 else 0 := by
  unfold top
  rw [show k-i = k-(i+1)+1 by omega,pow_succ,← Nat.div_div_eq_div_mul,
    Nat.testBit_eq_decide_div_mod_eq]
  split <;> rename_i he <;> simp only [decide_eq_true_eq] at he <;> omega

theorem double_next (x k m i : ℕ) (hm : 0 < m) (hi : i < k) :
    top x k (i+1) % m =
      if doubleIn x k m i < m then doubleIn x k m i else doubleIn x k m i - m := by
  have h : top x k (i+1) % m = doubleIn x k m i % m := by
    rw [top_next _ _ _ hi,doubleIn]
    rw [Nat.add_mod, Nat.add_mod (2 * (_ % m)), Nat.mul_mod, Nat.mul_mod 2 (_ % m), Nat.mod_mod]
  rw [h]
  split
  next h => exact Nat.mod_eq_of_lt h
  next h =>
    have := double_width x k m i hm
    rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega)]

variable {k : ℕ → ℕ}
theorem Gets.remainder (hk : Poly k) (hw : Poly w)
    (h : Gets S (num k) f) (hm : Gets S (num w) g)
    (hf : ∀ n x, f n x < 2^(k n))
    (hp : ∀ n x, 0 < g n x) (hg : ∀ n x, 2*g n x ≤ 2^(w n)) :
    Gets S (num w) (fun n x => f n x % g n x) := by
  let F (n i : ℕ) (x : A n) := top (f n x) (k n) i % g n x
  have h0 : Gets S (num w) (fun n => F n 0) := by
    apply (fixed (fun _ => 0)).congr
    intro n x
    simp [F,top,Nat.div_eq_of_lt (hf n x)]
  have he : Gets S (num w) (fun n => F n (k n)) := by
    apply unroll F hk h0
    intro i _
    let T := atStep S (num w) F i
    have hold : Gets T (num w) (fun n => F n (i n)) := prev
    have hb := (h.bitNat hf (fun n => k n - (i n + 1))).during
      (Easy.keep (S:=S) (Q:=num w) (f:=F) (i:=i))
    let d := fun n (x : A n) => doubleIn (f n x) (k n) (g n x) (i n)
    have hd : Gets T (num w) d :=
      nadd hw (nmul hw (fixed _) hold)
        (ite (narrow_num hw) hb.test (fixed _) (fixed _))
    have hd' (n : ℕ) (x : A n) : d n x < 2^(w n) :=
      (double_width _ _ _ _ (hp n x)).trans_le (hg n x)
    have hg' (n : ℕ) (x : A n) : g n x < 2^(w n) := by
      have := hp n x
      have := hg n x
      omega
    have hr : Gets T (num w) g := hm.reuse
    have hnext := ite (narrow_num hw) (hd.nlt hw hr hd' hg') hd
      (hd.nsub hw hr hd' hg')
    apply (ite (narrow_num hw) (Test.const fun n => i n < k n) hnext hold).congr
    intro n x
    by_cases hlt : i n < k n
    · rw [if_pos hlt]
      exact (double_next _ _ _ _ (hp n x) hlt).symm
    · rw [if_neg hlt]
      simp only [F,top,show k n - i n = 0 by omega, show k n - (i n + 1) = 0 by omega]
  simpa only [F,top,Nat.sub_self,pow_zero,Nat.div_one] using he

end SSEID.Circuit
end
