import Paper.LocalityFit
import Paper.LocalityCommon
import Paper.TransferSpares

/-! # Moving the endpoint of a comparison to the improved presentation -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Locality
open Williams Williams.StationaryTriangles WilliamsSSE.Calm WilliamsSSE.Bridge
open Matrix Polynomial WilliamsSSE.Delay WilliamsSSE.Elementary Filter
variable {I : Type} [Fintype I] [DecidableEq I] {M : Type} [AddCommGroup M] [Module Z M]
  {N m k d w H : ℕ} {A B D C E T : Block I} {a b : I → M}
  {s : I → ℤ} {P Q : Matrix I I Z}
open Williams.Restriction Williams.Restriction.Stable Williams.Restriction.Truncation
open Williams.Congruence Williams.Congruence.Slots
variable {e : I ↪ ℕ} {U V W : Matrix I I Z}

theorem Deep.stable (q : Deep N U) : StableWord U := by
  intro e
  obtain ⟨z,p,_⟩ := q.lift e le_rfl
  exact ⟨z,p⟩

theorem shifted (hn : 0 < N) (h : N ≤ k) (t : Lifts e N P Q a b)
    (c : layer P 0 = 1) (q : Deep N U) (r : V*U=1)
    (eq : (Truncation.reduce k).mapMatrix P = (Truncation.reduce k).mapMatrix (U*Q)) :
    ∃ p : Lifts e k P (U*Q) a (Marks.cols b V),
      push (downgrade h) (p.relative (by omega)) = t.relative hn := by
  obtain ⟨z,g,s⟩ := q.lift e (Nat.le_succ N)
  obtain ⟨W,w⟩ := Elementary.normalizer e k (Detection.det_initial c)
  let p : Pair P (U*Q) a (Marks.cols b V) :=
    { L := U*t.L
      D := t.D
      eqn := by rw [Matrix.mul_assoc,t.eqn,Matrix.mul_assoc]
      det := by
        rw [Matrix.det_mul,(Transfer.change_ring (RingHom.id Z) g).1,t.det,mul_one]
      det' := t.det'
      act := by rw [← Bridge.cols_mul,← Matrix.mul_assoc,r,Matrix.one_mul,t.act]
      left := Elementary.mul q.stable t.left
      right := t.right }
  let y : Lifts e k P (U*Q) a (Marks.cols b V) :=
    ⟨p,z*t.u,t.v,g.mul t.left_lift,t.right_lift,W,w,eq ▸ w⟩
  refine ⟨y,?_⟩
  rw [Lifts.relative,Lifts.relative,strip_downgrade]
  exact congrArg (strip (Truncation.aug hn)) (reduced h t w s)

end WilliamsSSE.Paper.Locality
end
