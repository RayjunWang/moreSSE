import Paper.LocalityTrack

/-! # The signed rule sees only the indicated entries of a walk -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Locality
open Williams Williams.StationaryTriangles
open WilliamsSSE.Signed WilliamsSSE.Periods WilliamsSSE.Orders
open WilliamsSSE.Patterns
open WilliamsSSE.LocalTest (reduce modM)
open WilliamsSSE.Calm Matrix
variable {I : Type} {m n N q d : ℕ} [NeZero d] {P : Mat m n} {Q : Mat n m}
  {h : Fin m → ℤ} {f₂ : Fin n → ℤ} {U : Rect m n} {V W : Rect n m} {G : Type} [AddCommGroup G]

open Classical

theorem closed_sum (f : Track d P Q → G) (p : ∀ x, ¬ Closed x → f x = 0) :
    ∑ x, f x = ∑ x : ClosedTracks d P Q, f x.val := by
  have z : ∑ x : {x : Track d P Q // ¬Closed x}, f x.val = 0 :=
    Finset.sum_eq_zero fun x _ => p _ x.property
  exact (Fintype.sum_subtype_add_sum_subtype Closed f).symm.trans (by rw [z,add_zero])

theorem single_sum (f : Fin d → G) (P : Mat m n) (Q : Mat n m) :
    total (rotation f) P Q = ∑ x : ClosedTracks d P Q, charge f x.val :=
  closed_sum (charge f) fun _ h => if_neg h

theorem double_sum (g : G) (P : Mat m n) (Q : Mat n m) :
    total (inversion d g) P Q =
      ∑ x : ClosedTracks d P Q, ∑ y : ClosedTracks d P Q, parity g x.val y.val := by
  rw [inversion_sum]
  refine (closed_sum _ ?_).trans ?_
  · exact fun x h => Finset.sum_eq_zero fun y _ => by simp [parity,h]
  apply Finset.sum_congr rfl
  intro x _
  exact closed_sum _ fun y h => by simp [parity,h]

theorem stat (p : RectFlat h f₂ U) (r : RectWalk f₂ h V) (s : RectWalk f₂ h W) (e : RectNear N f₂ h V W)
    (b : d ≤ N) (q : ℕ) (f : Fin d →+ G) (g : G) :
    total (statistic f g) (reduce q U) (reduce q V) =
      total (statistic f g) (reduce q U) (reduce q W) := by
  let z := relabel (q:=q) p r s b e
  rw [split_statistic,split_statistic,single_sum,single_sum,double_sum,double_sum]
  apply congrArg₂ (· + ·)
  · exact Fintype.sum_equiv z _ _ (fun _ => rfl)
  exact Fintype.sum_equiv z _ _ fun x => Fintype.sum_equiv z _ _ fun y => rfl

theorem price (p : RectFlat h f₂ U) (r : RectWalk f₂ h V) (s : RectWalk f₂ h W) (e : RectNear N f₂ h V W) :
    (SG.rule N).cost U V = (SG.rule N).cost U W := by
  let q := Differences.modulus (SG.Vector N) ((SG.plan N).patterns.degree+1)
  change (SG.plan N).patterns.cost (reduce q U) (reduce q V) =
    (SG.plan N).patterns.cost (reduce q U) (reduce q W)
  exact Finset.sum_congr rfl (fun i _ =>
    stat p r s e (show i.val+1 ≤ N from i.isLt) q
      ((SG.plan N).pay (i.val+1)) ((SG.plan N).parity _))

end WilliamsSSE.Paper.Locality
end
