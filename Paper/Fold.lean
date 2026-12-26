import Paper.ResidueBits

/-!
# Sums and conjunctions over polynomial-size tables
-/
set_option autoImplicit false
noncomputable section
namespace SSEID.Circuit
open Rates
open scoped Classical

def elem (J : Type) [Fintype J] [Nonempty J] (i : ℕ) : J :=
  (Fintype.equivFin J).symm ⟨i % Fintype.card J,Nat.mod_lt _ Fintype.card_pos⟩

theorem elem_val {J : Type} [Fintype J] [Nonempty J] (i : Fin (Fintype.card J)) :
    elem J i.val = (Fintype.equivFin J).symm i := by
  unfold elem
  congr 1
  exact Fin.ext (Nat.mod_eq_of_lt i.isLt)

theorem sum_table {J M : Type} [Fintype J] [Nonempty J] [AddCommMonoid M] (f : J → M) :
    (∑ i ∈ Finset.range (Fintype.card J), f (elem J i)) = ∑ j, f j := by
  rw [← Fin.sum_univ_eq_sum_range (fun i => f (elem J i))]
  exact Fintype.sum_equiv (Fintype.equivFin J).symm _ _ fun i => congrArg f (elem_val i)

variable {A B J : ℕ → Type} {S : Ports A} {Q : Ports B}
variable {m w : ℕ → ℕ}

theorem Test.range (P : ∀ n, A n → ℕ → Prop) (hm : Poly m)
    (h : ∀ i : ℕ → ℕ, Test S fun n x => P n x (i n)) :
    Test S fun n x => ∀ j < m n, P n x j := by
  let H (n i : ℕ) (x : A n) := ∀ j < i, P n x j
  unfold Test
  apply Cheap.unroll (S:=S) (fun n i x => @decide (H n i x) (Classical.propDecidable _)) hm
  · apply Cheap.congr (Cheap.const (S:=S) (fun _ => true))
    intro n x
    simp [H]
  · intro i _
    have hi : Test (fun n => S n ∪ single (fun x => @decide (H n (i n) x) (Classical.propDecidable _)))
        (fun n x => H n (i n) x) := Cheap.prev
    apply Test.congr (hi.and ((h i).during (Easy.given fun _ => Set.subset_union_left)))
    intro n x
    exact (Nat.forall_lt_succ_right).symm

variable [∀ n, Fintype (J n)] [∀ n, Nonempty (J n)]
theorem Test.all {P : ∀ n, A n → J n → Prop} (hj : Poly (fun n => Fintype.card (J n)))
    (h : ∀ j : ∀ n, J n, Test S fun n x => P n x (j n)) :
    Test S (fun n x => ∀ j, P n x j) := by
  apply (Test.range (fun n x i => P n x (elem (J n) i)) hj
    (fun i => h (fun n => elem (J n) (i n)))).congr
  intro n x
  constructor
  · intro ha j
    have hj := ha ((Fintype.equivFin _ j).val) (Fintype.equivFin _ j).isLt
    rwa [elem_val,Equiv.symm_apply_apply] at hj
  · exact fun h _ _ => h _

theorem Test.some {P : ∀ n, A n → J n → Prop} (hj : Poly (fun n => Fintype.card (J n)))
    (h : ∀ j : ∀ n, J n, Test S fun n x => P n x (j n)) :
    Test S (fun n x => ∃ j, P n x j) := by
  apply (Test.all (P:=fun n x j => ¬P n x j) hj (fun j => (h j).neg)).neg.congr
  intro n x
  simp

theorem Gets.sum [∀ n, AddCommMonoid (B n)]
    (hj : Poly (fun n => Fintype.card (J n)))
    (add : ∀ {R : Ports A} {f g : ∀ n, A n → B n},
      Gets R Q f → Gets R Q g → Gets R Q (fun n x => f n x + g n x))
    {f : ∀ n, A n → J n → B n}
    (h : ∀ j : ∀ n, J n, Gets S Q (fun n x => f n x (j n))) :
    Gets S Q (fun n x => ∑ j, f n x j) := by
  let F (n i : ℕ) (x : A n) := ∑ k ∈ Finset.range i, f n x (elem (J n) k)
  have h0 : Gets S Q (fun n => F n 0) := by
    simp only [F,Finset.range_zero,Finset.sum_empty]
    exact fixed _
  have ht : Gets S Q (fun n => F n (Fintype.card (J n))) := by
    apply unroll F hj h0
    intro i _
    simp only [F,Finset.sum_range_succ]
    exact add prev (h _ |>.reuse)
  exact ht.congr fun n x => sum_table _

theorem Gets.rsum (hw : Poly w) (hj : Poly (fun n => Fintype.card (J n)))
    {f : ∀ n, A n → J n → ZMod (2^(w n))}
    (h : ∀ j : ∀ n, J n, Gets S (rz w) (fun n x => f n x (j n))) :
    Gets S (rz w) (fun n x => ∑ j, f n x j) :=
  sum hj (radd hw) h

theorem Gets.nsum (hw : Poly w) (hj : Poly (fun n => Fintype.card (J n)))
    {f : ∀ n, A n → J n → ℕ}
    (h : ∀ j : ∀ n, J n, Gets S (num w) (fun n x => f n x (j n))) :
    Gets S (num w) (fun n x => ∑ j, f n x j) :=
  sum hj (nadd hw) h

theorem Gets.equal
    {f g : ∀ n, A n → J n → B n}
    (hj : Poly (fun n => Fintype.card (J n)))
    (eq : ∀ {u v : ∀ n, A n → B n},
      Gets S Q u → Gets S Q v → Test S (fun n x => u n x = v n x))
    (hf : Gets S (arr J Q) f) (hg : Gets S (arr J Q) g) :
    Test S (fun n x => f n x = g n x) := by
  apply (Test.all (P:=fun n x j => f n x j = g n x j) hj
    (fun j => eq (hf.item j) (hg.item j))).congr
  exact fun _ _ => funext_iff.symm

end SSEID.Circuit
end
