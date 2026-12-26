import Paper.AffineReturn

/-! # A lag can meet any choice of the two starting phases -/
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

theorem return_preserves (c : Phases g A p) (a : PrimitiveGraph (returnAt g A p))
    (e : Fintype.card I ≤ K) (rb : Recurrent B) (ib : Communicates B) (s : Lag A B U V k)
    (b : Phases h B q) (t : PrimitiveGraph (returnAt h B q)) (f : Fintype.card J ≤ K) :
    Preserves (returnLabels c a e) (returnLabels b t f) s := by
  obtain ⟨rfl,d,w⟩ := align c a b t rb ib s
  refine unchanged _ _ (t:=Actions.compose s (clock B d)) ?_
    (aligned_return c a e rb _ b t f w)
  intro x
  exact ((same_pre s _ _).mpr (clock_free x d)).trans (pre_mul s (clock B d) x)

structure Period (A : Matrix I I ℕ) where
  p : ℕ
  g : I → ℕ
  c : Phases g A p
  a : PrimitiveGraph (returnAt g A p)

theorem period_exists (r : Recurrent A) (i : Communicates A) (t : Nonempty I) :
    Nonempty (Period A) := by
  obtain ⟨o⟩ := t
  obtain ⟨p,g,c,e,d⟩ := find_phases r i o
  exact ⟨p,g,c,c.primitive i e d⟩

def component (r : Recurrent A) (i : Communicates A) (e : Fintype.card I ≤ K) :
    Labels A := by
  classical
  exact if a : Nonempty I then
    let z := (period_exists r i a).some
    returnLabels z.c z.a e
  else ⟨Fin 1,(empty_count (not_nonempty_iff.mp a)).some⟩

theorem component_preserves (ra : Recurrent A) (ia : Communicates A) (e : Fintype.card I ≤ K)
    (rb : Recurrent B) (ib : Communicates B) (f : Fintype.card J ≤ K) (s : Lag A B U V k) :
    Preserves (component ra ia e) (component rb ib f) s := by
  classical
  unfold component
  split
  · split
    · exact return_preserves _ _ _ rb ib s _ _ _
    exact just_one _ _ _ fun _ _ => Subsingleton.elim (α:=Fin 1) _ _
  intro x y z w _
  exact Subsingleton.elim (α:=Fin 1) _ _

end WilliamsSSE.Paper.AffineLabels
end
