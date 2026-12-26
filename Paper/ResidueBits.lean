import Paper.WordProduct

/-!
# Polynomial-size gates over the binary residue rings

The encoding of a natural records its low w bits. The encoding of
a residue is the ordinary representative in that range.
-/
set_option autoImplicit false
noncomputable section
namespace SSEID.Circuit
open Rates
open scoped Classical
variable {A B C : ℕ → Type} {S : Ports A} {Q : Ports B} {w v : ℕ → ℕ}

def via (Q : Ports B) (e : ∀ n, C n → B n) : Ports C :=
  fun n => read (e n) (Q n)

theorem Gets.via_iff {e : ∀ n, C n → B n} {f : ∀ n, A n → C n} :
    Gets S (via Q e) f ↔ Gets S Q (fun n x => e n (f n x)) := by
  simp only [Gets,via,read_comp,Function.comp_def]

def num (w : ℕ → ℕ) : Ports (fun _ => ℕ) :=
  via (bv w) (fun n => BitVec.ofNat (w n))

def rz (w : ℕ → ℕ) : Ports (fun n => ZMod (2^(w n))) :=
  via (num w) (fun _ => ZMod.val)

theorem narrow_num (hw : Poly w) : Narrow (num w) :=
  (narrow_bv hw).pull _
theorem narrow_rz (hw : Poly w) : Narrow (rz w) :=
  (narrow_num hw).pull _

variable {a b : ∀ n, A n → ℕ}
variable {f g : ∀ n, A n → ZMod (2^(w n))}

theorem Gets.toBV (h : Gets S (num w) a) :
    Gets S (bv w) (fun n x => BitVec.ofNat (w n) (a n x)) :=
  via_iff.mp h
theorem Gets.rval (h : Gets S (rz w) f) :
    Gets S (num w) (fun n x => (f n x).val) :=
  via_iff.mp h

theorem Gets.nadd (hw : Poly w) (h : Gets S (num w) a) (k : Gets S (num w) b) :
    Gets S (num w) (fun n x => a n x + b n x) := by
  apply via_iff.mpr
  simp only [BitVec.ofNat_add]
  exact h.toBV.bvAdd hw k.toBV

theorem Gets.nmul (hw : Poly w) (h : Gets S (num w) a) (k : Gets S (num w) b) :
    Gets S (num w) (fun n x => a n x * b n x) := by
  apply via_iff.mpr
  simp only [BitVec.ofNat_mul]
  exact h.toBV.bvMul hw k.toBV

theorem Gets.nresize (hv : Poly v) (h : Gets S (num w) a)
    (ha : ∀ n x, a n x < 2^(w n)) : Gets S (num v) a := by
  apply via_iff.mpr
  apply (h.toBV.resize hv).congr
  intro n x
  rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (ha n x)]

theorem Gets.nlt (hw : Poly w) (h : Gets S (num w) a) (k : Gets S (num w) b)
    (ha : ∀ n x, a n x < 2^(w n)) (hb : ∀ n x, b n x < 2^(w n)) :
    Test S (fun n x => a n x < b n x) := by
  apply (h.toBV.bvLt hw k.toBV).congr
  intro n x
  rw [BitVec.toNat_ofNat,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (ha n x),Nat.mod_eq_of_lt (hb n x)]

theorem Gets.ofNatR (h : Gets S (num w) a) :
    Gets S (rz w) (fun n x => (a n x : ZMod (2^(w n)))) := by
  apply via_iff.mpr
  apply via_iff.mpr
  apply h.toBV.congr
  intro n x
  apply BitVec.eq_of_toNat_eq
  rw [ZMod.val_natCast,BitVec.toNat_ofNat,BitVec.toNat_ofNat,Nat.mod_mod]

theorem Gets.radd (hw : Poly w) (h : Gets S (rz w) f) (k : Gets S (rz w) g) :
    Gets S (rz w) (fun n x => f n x + g n x) := by
  apply (h.rval.nadd hw k.rval).ofNatR.congr
  intro n x
  rw [Nat.cast_add,ZMod.natCast_zmod_val,ZMod.natCast_zmod_val]

theorem Gets.rmul (hw : Poly w) (h : Gets S (rz w) f) (k : Gets S (rz w) g) :
    Gets S (rz w) (fun n x => f n x * g n x) := by
  apply (h.rval.nmul hw k.rval).ofNatR.congr
  intro n x
  rw [Nat.cast_mul,ZMod.natCast_zmod_val,ZMod.natCast_zmod_val]

theorem Gets.rneg (hw : Poly w) (h : Gets S (rz w) f) :
    Gets S (rz w) (fun n x => - f n x) := by
  apply (h.rmul hw (fixed (fun _ => -1))).congr
  intro n x
  rw [mul_neg_one]

theorem Gets.rsub (hw : Poly w) (h : Gets S (rz w) f) (k : Gets S (rz w) g) :
    Gets S (rz w) (fun n x => f n x - g n x) := by
  simpa only [sub_eq_add_neg] using h.radd hw (k.rneg hw)

theorem Gets.req (hw : Poly w) (h : Gets S (rz w) f) (k : Gets S (rz w) g) :
    Test S (fun n x => f n x = g n x) := by
  apply (h.rval.toBV.bvEq hw k.rval.toBV).congr
  intro n x
  constructor
  · intro he
    apply ZMod.val_injective _
    have hu := congrArg BitVec.toNat he
    rwa [BitVec.toNat_ofNat,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (f n x).val_lt,
      Nat.mod_eq_of_lt (g n x).val_lt] at hu
  · intro he
    rw [he]

end SSEID.Circuit
end
