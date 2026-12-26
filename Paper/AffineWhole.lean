import Paper.AffineProduct

/-! # Every self-lag preserves equality of sums on the component product -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.AffineLabels
open Williams Williams.Components Matrix Stationary _root_.WilliamsSSE.Paper.Joint
open WilliamsSSE.Signed (Mat)
variable {I J D : Type} [Fintype I] [Fintype J] [Fintype D]
    [DecidableEq I] [DecidableEq J] [DecidableEq D] {m n p k d q N K i j : ℕ}
    {A : Matrix I I ℕ} {B : Matrix J J ℕ} {C : Matrix D D ℕ}
    {U : Matrix I J ℕ} {V : Matrix J I ℕ} {R : Matrix J D ℕ} {S : Matrix D J ℕ}
    {g : I → ℕ} {h : J → ℕ}
variable {P Q : Matrix I I ℕ} {c : Labels A} {x y z w : Mark A}

theorem product_preserves (a : Filtered g g A) (s : Internal g A) (r : Recurrent A)
    (v : ∀ y, g y<m) (u : Lag A A P Q k) :
    Preserves (product a s r v) (product a s r v) u := by
  intro x y z w p
  rw [product_iff] at p ⊢
  intro i
  by_cases h : ∃ b, g b=i.val
  · obtain ⟨b,e⟩ := match_cell a s r u i h
    have l := factor_preserves a s r u e
      (part a x (g b)) (part a y (g b)) (part a z (g b)) (part a w (g b))
      (p ⟨g b,v b⟩)
    exact (replace _ (restrict_pre a u a e x) (restrict_pre a u a e y)
      (restrict_pre a u a e z) (restrict_pre a u a e w)).mpr l
  have q : IsEmpty (Cell g i) := ⟨fun b => h ⟨b.val,b.property⟩⟩
  have eq (x y : Mark (block g i i A)) :
      (factor a s r i).c.pay x=(factor a s r i).c.pay y :=
    ((factor a s r i).c.test _ _).mp (same_empty q _ _)
  exact congrArg₂ (·+·) (eq _ _) (eq _ _)

def rangeSize (A : Matrix I I ℕ) := (Finset.univ.sup (levels A))+1

theorem inside (A : Matrix I I ℕ) (x : I) : levels A x < rangeSize A :=
  Nat.lt_succ_of_le (Finset.le_sup (f:=levels A) (Finset.mem_univ x))

def canonical (r : Recurrent A) : Labels A :=
  product (levels_filtered A) (levels_internal A) r (inside A)

theorem natural (r : Recurrent A) (u : Lag A A P Q k) :
    Preserves (canonical r) (canonical r) u :=
  product_preserves _ _ _ _ _

end WilliamsSSE.Paper.AffineLabels
end
