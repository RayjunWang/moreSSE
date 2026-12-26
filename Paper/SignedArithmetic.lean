import Paper.ChoiceCircuit

/-!
# Integer linear algebra on binary wires

Arithmetic is carried out modulo the entry capacity until a comparison
or conversion to a natural is needed. At these operations the invariant
supplies the required range.
-/
set_option autoImplicit false
noncomputable section
namespace SSEID.Circuit
open Rates Enrollment Matrix
open scoped Classical

def integer (w : ℕ → ℕ) : Ports (fun _ => ℤ) :=
  via (rz w) (fun n z => (z : ZMod (2^(w n))))
def zvec (d w : ℕ → ℕ) := arr (fun n => Fin (d n)) (integer w)
def ztable (d w : ℕ → ℕ) : Ports (fun n => Square (d n)) :=
  via (arr (fun n => Fin (d n)) (zvec d w)) (fun _ M i j => M i j)

variable {A : ℕ → Type} {S : Ports A} {w d : ℕ → ℕ}
variable {f g : ∀ n, A n → ℤ}

theorem narrow_integer (hw : Poly w) : Narrow (integer w) :=
  (narrow_rz hw).pull _

theorem narrow_zvec (hd : Poly d) (hw : Poly w) : Narrow (zvec d w) :=
  (narrow_integer hw).arr (poly_fin hd)
theorem narrow_ztable (hd : Poly d) (hw : Poly w) : Narrow (ztable d w) :=
  ((narrow_zvec hd hw).arr (poly_fin hd)).pull _

theorem Gets.zval (h : Gets S (integer w) f) :
    Gets S (rz w) (fun n x => (f n x : ZMod (2^(w n)))) := via_iff.mp h

theorem Gets.zadd (hw : Poly w) (h : Gets S (integer w) f) (k : Gets S (integer w) g) :
    Gets S (integer w) (fun n x => f n x + g n x) := by
  apply via_iff.mpr
  simp only [Int.cast_add]
  exact h.zval.radd hw k.zval

theorem Gets.zmul (hw : Poly w) (h : Gets S (integer w) f) (k : Gets S (integer w) g) :
    Gets S (integer w) (fun n x => f n x * g n x) := by
  apply via_iff.mpr
  simp only [Int.cast_mul]
  exact h.zval.rmul hw k.zval

theorem Gets.natInt {a : ∀ n, A n → ℕ} (h : Gets S (num w) a) :
    Gets S (integer w) (fun n x => (a n x : ℤ)) := by
  apply via_iff.mpr
  simp only [Int.cast_natCast]
  exact h.ofNatR

theorem Gets.positiveInt (h : Gets S (integer w) f)
    (hpos : ∀ n x, 0 ≤ f n x ∧ f n x < 2^(w n)) :
    Gets S (num w) (fun n x => (f n x).toNat) := by
  apply h.zval.rval.congr
  intro n x
  obtain ⟨h₁,h₂⟩ := hpos n x
  have hb : (f n x).toNat < 2^(w n) := by
    have he : ((f n x).toNat : ℤ) < 2^(w n) := by rwa [Int.toNat_of_nonneg h₁]
    exact_mod_cast he
  have heq : (f n x : ZMod (2^(w n))) = ((f n x).toNat : ZMod (2^(w n))) := by
    rw [← Int.cast_natCast,Int.toNat_of_nonneg h₁]
  rw [heq,ZMod.val_natCast_of_lt hb]

theorem Gets.zlt (hw : Poly w) (h : Gets S (integer w) f) (k : Gets S (integer w) g)
    (hf : ∀ n x, 0 ≤ f n x ∧ f n x < 2^(w n))
    (hg : ∀ n x, 0 ≤ g n x ∧ g n x < 2^(w n)) :
    Test S (fun n x => f n x < g n x) := by
  have he := h.zval.rval.nlt hw k.zval.rval
    (fun _ _ => ZMod.val_lt _) (fun _ _ => ZMod.val_lt _)
  apply he.congr
  have aux (k : ℕ) (a : ℤ) (ha : 0 ≤ a ∧ a < 2^k) :
      (((a : ZMod (2^k)).val : ℕ) : ℤ) = a := by
    have hh : a.toNat < 2^k := by
      have : (a.toNat : ℤ) < 2^k := by rw [Int.toNat_of_nonneg ha.1]; exact ha.2
      exact_mod_cast this
    have h' : (a : ZMod (2^k)) = (a.toNat : ZMod (2^k)) := by
      rw [← Int.cast_natCast,Int.toNat_of_nonneg ha.1]
    rw [h',ZMod.val_natCast_of_lt hh,Int.toNat_of_nonneg ha.1]
  intro n x
  have := aux _ _ (hf n x)
  have := aux _ _ (hg n x)
  omega

theorem Gets.zsum (hw : Poly w) (hd : Poly d) [∀ n, Nonempty (Fin (d n))]
    {u : ∀ n, A n → Fin (d n) → ℤ}
    (h : ∀ i : ∀ n, Fin (d n), Gets S (integer w) (fun n x => u n x (i n))) :
    Gets S (integer w) (fun n x => ∑ i, u n x i) :=
  sum (poly_fin hd) (zadd hw) h

variable {U V : ∀ n, A n → Square (d n)} {u : ∀ n, A n → Enrollment.Vector (d n)}

theorem Gets.atZ (h : Gets S (ztable d w) U) (i j : ∀ n, Fin (d n)) :
    Gets S (integer w) (fun n x => U n x (i n) (j n)) :=
  ((via_iff.mp h).item i).item j

theorem Gets.matrix (hd : Poly d) [∀ n, Nonempty (Fin (d n))]
    (h : ∀ i j : ∀ n, Fin (d n), Gets S (integer w) (fun n x => U n x (i n) (j n))) :
    Gets S (ztable d w) U := by
  apply via_iff.mpr
  exact array (poly_fin hd) fun i => array (poly_fin hd) (h i)

theorem Gets.matMul (hd : Poly d) (hw : Poly w) [∀ n, Nonempty (Fin (d n))]
    (h : Gets S (ztable d w) U) (k : Gets S (ztable d w) V) :
    Gets S (ztable d w) (fun n x => U n x * V n x) := by
  apply matrix hd
  intro i j
  simp only [Matrix.mul_apply]
  exact zsum hw hd fun t => zmul hw (h.atZ i t) (k.atZ t j)

theorem Gets.mulVec (hd : Poly d) (hw : Poly w) [∀ n, Nonempty (Fin (d n))]
    (h : Gets S (ztable d w) U) (k : Gets S (zvec d w) u) :
    Gets S (zvec d w) (fun n x => U n x *ᵥ u n x) :=
  array (poly_fin hd) fun i => zsum hw hd fun j => zmul hw (h.atZ i j) (k.item j)

theorem Gets.vecMul (hd : Poly d) (hw : Poly w) [∀ n, Nonempty (Fin (d n))]
    (h : Gets S (ztable d w) U) (k : Gets S (zvec d w) u) :
    Gets S (zvec d w) (fun n x => u n x ᵥ* U n x) :=
  array (poly_fin hd) fun i => zsum hw hd fun j => zmul hw (k.item j) (h.atZ j i)

end SSEID.Circuit
end
