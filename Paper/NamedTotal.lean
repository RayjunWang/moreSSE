import Paper.NamedPrice

/-! # Computing the positive rule and extending to signed factors -/
set_option autoImplicit false
section
namespace WilliamsSSE.Paper.Named
open Williams Williams.PositiveDelay Williams.Components Stationary Matrix
open WilliamsSSE.Signed (Mat Chain)
variable {m n p k j q i N c d : ℕ} {A : Mat m m} {B : Mat n n} {D₁ : Mat p p}
  {U : Mat m n} {V : Mat n m} {P : Mat n p}
  {X : ZMat m n} {Y : ZMat n m} {Z : ZMat n p} {u v : SG.Vector N}
open Orders Patterns
variable [NeZero d] {G : Type} [AddCommGroup G] {X₁ Y₁ : Type}
  [LinearOrder X₁] [LinearOrder Y₁]

def measure (pay : Fin d →+ G) (p : G) (U : Mat m n) (V : Mat n m) : G :=
  (∑ x : Track d U V, turns (fun i => pay (-i)) x) +
  ∑ x : Track d U V, ∑ y : Track d U V, inversions p x y

theorem measure_eq (pay : Fin d →+ G) (p : G) (U : Mat m n) (V : Mat n m) :
    measure pay p U V = total (Periods.statistic pay p) U V := by
  rw [Periods.split_statistic,Orders.rotation_sum,Orders.inversion_sum]
  simp only [measure,turns_eq,inversions_eq]

def weights (N : ℕ) (U : Mat m n) (V : Mat n m) : SG.Vector N :=
  ∑ i : Fin N, measure (SG.rotation N (i.val+1)) (SG.sign N (i.val+1)) U V

def modSize (N : ℕ) :=
  Fintype.card (SG.Vector N)^(Finset.univ.sup (fun i : Fin N => Fintype.card (Fin (i.val+1) ⊕ Fin (i.val+1)) * 2)+1)-1

def cost (N : ℕ) (X : ZMat m n) (Y : ZMat n m) : SG.Vector N :=
  weights N (LocalTest.reduce (modSize N) X) (LocalTest.reduce (modSize N) Y)

theorem cost_eq (N : ℕ) (X : ZMat m n) (Y : ZMat n m) :
    cost N X Y = (SG.rule N).cost X Y := by
  unfold cost weights modSize
  simp only [measure_eq]
  simp only [SG.rule,Patterns.Family.rule,PositiveRule.signed,PositiveRule.extend,
    Patterns.Family.cost,Differences.modulus,Nat.card_eq_fintype_card]
  rfl

end WilliamsSSE.Paper.Named
end
