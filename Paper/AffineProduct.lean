import Paper.AffinePart

/-! # Coordinates in the product of component label groups -/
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

def factor (a : Filtered g g A) (s : Internal g A) (r : Recurrent A) (i : ℕ) :
    Labels (block g i i A) :=
  component (recurrent_block a r i) (internal_block a s i) (Colours.size g i)

def product (a : Filtered g g A) (s : Internal g A) (r : Recurrent A) (v : ∀ y, g y<m) :
    Labels A where
  G := (i : Fin m) → (factor a s r i).G
  c := classify (G:=fun i => (factor a s r i).G) a s r v (fun i => (factor a s r i).c)

theorem product_iff (a : Filtered g g A) (s : Internal g A) (r : Recurrent A)
    (v : ∀ y, g y<m) :
    EqualSums (product a s r v) x y z w ↔ ∀ i : Fin m,
      EqualSums (factor a s r i) (part a x i) (part a y i) (part a z i) (part a w i) := by
  change (fun i : Fin m => (factor a s r i).c.pay (part a x i) +
      (factor a s r i).c.pay (part a y i)) =
    (fun i : Fin m => (factor a s r i).c.pay (part a z i) +
      (factor a s r i).c.pay (part a w i)) ↔ _
  exact funext_iff

theorem factor_preserves (a : Filtered g g A) (s : Internal g A) (r : Recurrent A)
    (u : Lag A A P Q k) (e : ∀ y, advance g P y=i ↔ g y=j) :
    Preserves (factor a s r i) (factor a s r j) (along a u e) :=
  component_preserves _ _ _ _ _ _ (along a u e)

end WilliamsSSE.Paper.AffineLabels
end
