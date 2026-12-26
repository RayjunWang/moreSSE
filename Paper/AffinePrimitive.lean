import Paper.AffineTranslate

/-! # A common cutoff for primitive coordinates, including trivial classes -/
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
variable {M : Mat m m} {T : Mat n n} {P : Mat m n} {Q : Mat n m}

def singleton (c : Classifier A Unit) : Labels A where
  G := Fin 1
  c := c.rename (Equiv.ofUnique _ _)

def base (a : PrimitiveGraph M) (t : SG.Tail M N) : Labels M where
  G := Values M N
  c := _root_.WilliamsSSE.Paper.Joint.primitive a t

theorem period_tail (a : PrimitiveGraph M) (b : m ≤ K) (e : ¬(m=1 ∧ M=1)) :
    SG.Tail M (Colours.degree K) := by
  have p := (Growth.bounded a b).resolve_left e
  let _ := a.1
  exact fun d _ hd => Growth.exists_period p (Growth.horizon_pos _) d hd.le

def chart (a : PrimitiveGraph M) (b : m ≤ K) : Labels M := by
  classical
  exact if e : m=1 ∧ M=1 then singleton (_root_.WilliamsSSE.Paper.Joint.trivial a e.1 e.2)
    else base a (period_tail a b e)

theorem chart_preserves (a : PrimitiveGraph M) (b : m ≤ K)
    (c : PrimitiveGraph T) (d : n ≤ K) (s : Lag M T P Q k) :
    Preserves (chart a b) (chart c d) s := by
  classical
  unfold chart
  split
  · intro x y z w _
    exact Subsingleton.elim (α:=Fin 1) _ _
  split
  · exact just_one _ _ _ fun _ _ => Subsingleton.elim (α:=Fin 1) _ _
  exact fun x y z w h => translates (N:=Colours.degree K) s x y z w h

def primitive (a : PrimitiveGraph A) (b : Fintype.card I ≤ K) : Labels A :=
  renumber A (Fintype.equivFin I).symm
    (chart (Corners.prim_change a (Fintype.equivFin I).symm) b)

theorem primitive_preserves (a : PrimitiveGraph A) (b : Fintype.card I ≤ K)
    (c : PrimitiveGraph B) (d : Fintype.card J ≤ K) (s : Lag A B U V k) :
    Preserves (primitive a b) (primitive c d) s :=
  rename_preserves _ _ s _ _ (chart_preserves _ _ _ _ _)

end WilliamsSSE.Paper.AffineLabels
end
