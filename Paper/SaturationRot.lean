import Paper.SaturationSupport

/-! # Fixed powers of the compatible rotation words -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Saturation
open Williams Williams.Components Williams.PositiveDelay Matrix
open Williams.Rounding Williams.Crossing Williams.Rounding.Hub WilliamsSSE.Bridge
open Signed (Mat)
variable {m n N k : ℕ} {A : Mat m m} {I : Type} [Fintype I] [DecidableEq I]
  {s : Estimate.Scale} {r R f : ℝ} {z : Z} {w : S} {L : I → Z}
  {M : Type} [AddCommGroup M] [Module Z M] {u : Fin m → M}

open Williams.Restriction Williams.Restriction.Stable Williams.Restriction.Truncation
open Williams.Congruence
variable {e : I ↪ ℕ} {v y : St (RingAt k)} {P Q T D : Matrix I I Z}
  {a b : I → M}

open Williams.Layer
variable {i j l : I} {c : ℝ}
  {X Y : (n : ℕ) → St (RingAt n)}
  {x y : (n : ℕ) → RingAt n}

namespace BoundedLift

theorem rotation (hr : 0 ≤ R) (h : R < 1) (g : Support e i) (k : ℕ) :
    BoundedLift R e i (fun n => rot n k) := by
  by_cases a : k = 0
  · simpa only [rot,a,↓reduceIte] using one R e i
  have o := Parameter.one R
  have c := Both.change hr g (a:=0) (b:=1) (by decide) (by decide) (by decide) o o
  have norm := Both.mul hr
    (Both.change hr g (a:=0) (b:=2) (by decide) (by decide) (by decide)
      (Parameter.factor hr k) (Parameter.inverse hr h k))
    (Both.change hr g (a:=0) (b:=2) (by decide) (by decide) (by decide) o.neg o.neg)
  have t := Parameter.variableX hr
  have u := Parameter.power hr k
  have left := Both.mul hr
    (Both.mul hr (Both.step hr g (a:=0) (b:=1) (by decide) (by decide) (by decide) t.neg) c)
    (Both.step hr g (a:=0) (b:=1) (by decide) (by decide) (by decide) u.neg)
  have right := Both.mul hr
    (Both.mul hr (Both.step hr g (a:=1) (b:=0) (by decide) (by decide) (by decide) u) c)
    (Both.step hr g (a:=1) (b:=0) (by decide) (by decide) (by decide) t)
  simp only [rot,a,↓reduceIte]
  exact (Both.mul hr (Both.mul hr (Both.mul hr norm.inv left) norm) right.inv).1

theorem digits (hr : 0 ≤ R) (h : R < 1) (g : Support e i)
    (l k : ℕ) (d : Digits l k) :
    BoundedLift R e i (fun n => combine n l k d) := by
  induction k with
  | zero => simp only [combine];exact one _ _ _
  | succ k ih =>
    simp only [combine]
    exact mul hr ((rotation hr h g (l+k)).pow hr d.1.val) (ih d.2)

end BoundedLift

theorem Lift.descend (h : Lift e v P) (le : N ≤ k) :
    Lift e (push (downgrade le) v) P := by
  obtain ⟨u,b,rfl⟩ := h.word
  exact ⟨h.det,h.stable,u,b,(push_reduce le u).symm⟩

end WilliamsSSE.Paper.Saturation
end
