import Paper.SchurChart

/-! # Polynomial presentation pairs on a fixed frame -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Transport
open Williams Williams.Restriction Williams.Restriction.Stable
open Williams.Restriction.Truncation Williams.Layer
open Williams.Congruence Williams.Congruence.Slots WilliamsSSE.Bridge
open Williams.StationaryTriangles Layers SchurLift
variable {n N k K : ℕ} {e : Fin n ↪ ℕ} {h : 0 < N}
  {M : Type} [AddCommGroup M] [Module Z M]
  {P Q D : Matrix (Fin n) (Fin n) Z} {a b c : Fin n → M}
  {U V W : St (RingAt N)} {v w : SG.Vector N}

open Detection (forward backward adj_det adj_stable)

def identity (P : Matrix (Fin n) (Fin n) Z) (a : Fin n → M) : Pair P P a a where
  L := 1
  D := 1
  eqn := by rw [Matrix.one_mul,Matrix.mul_one]
  det := Matrix.det_one
  det' := Matrix.det_one
  act := cols_id a
  left := Elementary.identity
  right := Elementary.identity

def compose (p : Pair P Q a b) (q : Pair Q D b c) : Pair P D a c where
  L := q.L*p.L
  D := q.D*p.D
  eqn := by rw [Matrix.mul_assoc,p.eqn,← Matrix.mul_assoc,q.eqn,Matrix.mul_assoc]
  det := by rw [Matrix.det_mul,q.det,p.det,one_mul]
  det' := by rw [Matrix.det_mul,q.det',p.det',one_mul]
  act := by rw [cols_mul,q.act,p.act]
  left := Elementary.mul q.left p.left
  right := Elementary.mul q.right p.right

def reverse (p : Pair P Q a b) : Pair Q P b a where
  L := p.L.adjugate
  D := p.D.adjugate
  eqn := by
    have u := congrArg (fun x => p.L.adjugate*x*p.D.adjugate) p.eqn
    rw [← Matrix.mul_assoc,backward p.det,Matrix.one_mul,← Matrix.mul_assoc _ Q p.D,
      Matrix.mul_assoc _ p.D,forward p.det',Matrix.mul_one] at u
    exact u.symm
  det := adj_det p.det
  det' := adj_det p.det'
  act := by
    refine (congrArg (fun y => Marks.cols y p.L.adjugate) p.act).symm.trans ?_
    rw [← cols_mul,forward p.det,cols_id]
  left := adj_stable p.det p.left
  right := adj_stable p.det' p.right

structure Arrow (h : 0 < N) (e : Fin n ↪ ℕ) (P Q : Matrix (Fin n) (Fin n) Z)
    (a b : Fin n → M) (U V : St (RingAt N)) (v : SG.Vector N) extends Pair P Q a b where
  lhs : St Z
  rhs : St Z
  left_lift : Displays e lhs L
  right_lift : Displays e rhs D
  comparison : Character.comparison (reduce N) U V lhs rhs=(encode h v).val

theorem central (h : 0 < N) (v : SG.Vector N) (z : St (RingAt N)) :
    Commute (encode h v).val z := kernel_central (encode h v).property.1 z

end WilliamsSSE.Paper.Transport
end
