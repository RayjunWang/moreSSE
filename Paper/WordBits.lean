import Paper.Unroll

/-!
# Fixed-width binary inputs and carry propagation

Out-of-range bit queries return zero. Each bit of a masked integer may
be requested with arbitrary nonuniform index advice.
-/
set_option autoImplicit false
noncomputable section
namespace SSEID.Circuit
open Rates
open scoped Classical

theorem range_width {X J : Type} [Fintype J] (a : J → Wire X) :
    Width (Set.range a) (Fintype.card J) :=
  ⟨Finset.univ.image a,Finset.card_image_le.trans_eq Finset.card_univ,
    fun _ ⟨i,hi⟩ => Finset.mem_image.mpr ⟨i,Finset.mem_univ i,hi⟩⟩

variable {A B J : ℕ → Type} {S : Ports A} {w m : ℕ → ℕ}

def codeOf (e : ∀ n, J n → Wire (B n)) : Ports B := fun n => Set.range (e n)

theorem narrow_codeOf [∀ n, Fintype (J n)] (e : ∀ n, J n → Wire (B n))
    (hp : Poly (fun n => Fintype.card (J n))) : Narrow (codeOf e) :=
  ⟨_,hp,fun _ => range_width _⟩

theorem Gets.by_bits {f : ∀ n, A n → B n} [∀ n, Fintype (J n)] [∀ n, Nonempty (J n)]
    (e : ∀ n, J n → Wire (B n)) (hp : Poly (fun n => Fintype.card (J n)))
    (h : ∀ j : ∀ n, J n, Cheap S (fun n x => e n (j n) (f n x))) :
    Gets S (codeOf e) f := by
  have ht := Easy.all (S:=S)
    (fun n j => single (fun x => e n j (f n x))) hp h
  apply ht.out
  rintro n _ ⟨_,⟨j,rfl⟩,rfl⟩
  exact Set.mem_iUnion.mpr ⟨j,rfl⟩

theorem poly_fin (hw : Poly w) : Poly (fun n => Fintype.card (Fin (w n))) := by
  simpa only [Fintype.card_fin] using hw

theorem Cheap.gate3 {a b c : ∀ n, A n → Bool} (op : Bool → Bool → Bool → Bool)
    (ha : Cheap S a) (hb : Cheap S b) (hc : Cheap S c) :
    Cheap S fun n x => op (a n x) (b n x) (c n x) := by
  apply (ha.mux (Cheap.gate (op true) hb hc) (Cheap.gate (op false) hb hc)).congr
  intro n x
  cases a n x <;> rfl

theorem Cheap.test {b : ∀ n, A n → Bool} (h : Cheap S b) :
    Test S (fun n x => b n x = true) := by
  apply h.congr
  intro n x
  simp

def bv (w : ℕ → ℕ) : Ports (fun n => BitVec (w n)) :=
  codeOf (fun n (j : Fin (w n+1)) (x : BitVec (w n)) => x.getLsbD j.val)

theorem narrow_bv (hw : Poly w) : Narrow (bv w) :=
  narrow_codeOf _ (poly_fin (hw.add (poly_const 1)))

variable {f g : ∀ n, A n → BitVec (w n)}

theorem Gets.bit (h : Gets S (bv w) f) (i : ℕ → ℕ) :
    Cheap S (fun n x => (f n x).getLsbD (i n)) := by
  apply h.probe (b:=fun n x => x.getLsbD (i n))
  intro n
  refine ⟨⟨min (i n) (w n),by omega⟩,funext fun x => ?_⟩
  change x.getLsbD (min (i n) (w n)) = _
  rcases le_total (i n) (w n) with h|h
  · rw [min_eq_left h]
  · rw [min_eq_right h,x.getLsbD_of_ge _ le_rfl,x.getLsbD_of_ge _ h]

theorem Gets.bits (hw : Poly w)
    (h : ∀ i : ℕ → ℕ, (∀ n, i n ≤ w n) → Cheap S (fun n x => (f n x).getLsbD (i n))) :
    Gets S (bv w) f :=
  by_bits (fun n (j : Fin (w n+1)) (x : BitVec (w n)) => x.getLsbD j.val)
    (poly_fin (hw.add (poly_const 1))) (fun j =>
      h (fun n => (j n).val) fun n => Nat.le_of_lt_succ (j n).isLt)

theorem Gets.carry (hf : Gets S (bv w) f) (hg : Gets S (bv w) g)
    (c : Bool) (hm : Poly m) :
    Cheap S (fun n x => BitVec.carry (m n) (f n x) (g n x) c) := by
  apply Cheap.unroll (fun n j x => BitVec.carry j (f n x) (g n x) c) hm
  · simp only [BitVec.carry_zero]
    exact Cheap.const _
  · intro i _
    simp only [BitVec.carry_succ]
    apply Cheap.gate3 Bool.atLeastTwo
    · exact (hf.bit i).during (Easy.given fun _ => Set.subset_union_left)
    · exact (hg.bit i).during (Easy.given fun _ => Set.subset_union_left)
    · exact Cheap.prev

theorem Gets.bvAdd (hw : Poly w) (hf : Gets S (bv w) f) (hg : Gets S (bv w) g) :
    Gets S (bv w) (fun n x => f n x + g n x) := by
  apply bits hw
  intro i hi
  have h := Cheap.gate (· ^^ ·) (hf.bit i)
    (Cheap.gate (· ^^ ·) (hg.bit i) (hf.carry hg false (hw.of_bound hi)))
  apply (Cheap.gate (· && ·) (Cheap.const (S:=S) (fun n => decide (i n < w n))) h).congr
  intro n x
  by_cases hlt : i n < w n
  · simp only [hlt,decide_true,Bool.true_and,BitVec.getLsbD_add hlt]
  · simp only [hlt,decide_false,Bool.false_and,BitVec.getLsbD_of_ge _ _ (le_of_not_gt hlt)]

theorem Gets.bvNot (hw : Poly w) (hf : Gets S (bv w) f) :
    Gets S (bv w) (fun n x => ~~~(f n x)) := by
  apply bits hw
  intro i _
  simp only [BitVec.getLsbD_not]
  exact Cheap.gate (fun a b => a && !b) (Cheap.const _) (hf.bit i)

theorem Gets.bvNeg (hw : Poly w) (hf : Gets S (bv w) f) :
    Gets S (bv w) (fun n x => -(f n x)) := by
  simp only [BitVec.neg_eq_not_add]
  exact bvAdd hw (hf.bvNot hw) (fixed _)

theorem Gets.bvLt (hw : Poly w) (hf : Gets S (bv w) f) (hg : Gets S (bv w) g) :
    Test S (fun n x => (f n x).toNat < (g n x).toNat) := by
  have h := hf.carry (hg.bvNot hw) true hw
  apply (Cheap.gate (fun a _ => !a) h h).test.congr
  intro n x
  rw [← BitVec.ult_eq_not_carry,BitVec.ult_iff_toNat_lt]

end SSEID.Circuit
end
