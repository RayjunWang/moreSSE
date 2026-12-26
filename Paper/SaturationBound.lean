import Paper.SaturationShrink

/-! # Uniformly bounded polynomial representatives with one untouched mark -/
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

theorem Fixed.mul (p : Fixed P i) (q : Fixed Q i) : Fixed (P*Q) i := by
  intro j
  calc
    _ = (P*(1 : Matrix I I Z)) j i := by simp only [Matrix.mul_apply,show ∀ t, Q t i = (1 : Matrix I I Z) t i from q]
    _ = _ := by rw [Matrix.mul_one,p j]

def BoundedLift (R : ℝ) (e : I ↪ ℕ) (i : I) (X : (n : ℕ) → St (RingAt n)) : Prop :=
  ∃ c, ∀ n, ∃ P, Lift e (X n) P ∧ Fixed P i ∧ Bound R c (castM P)

theorem BoundedLift.one (R : ℝ) (e : I ↪ ℕ) (i : I) :
    BoundedLift R e i (fun _ => 1) :=
  ⟨1,fun k => ⟨_,.identity _ k,fun _ => rfl,by rw [cast_one];exact .one _⟩⟩

theorem BoundedLift.mul (hr : 0 ≤ R) (p : BoundedLift R e i X) (q : BoundedLift R e i Y) :
    BoundedLift R e i (fun n => X n * Y n) := by
  obtain ⟨a,p⟩ := p
  obtain ⟨b,q⟩ := q
  refine ⟨a*b,fun n => ?_⟩
  obtain ⟨P,u,v,w⟩ := p n
  obtain ⟨Q,t,g,h⟩ := q n
  exact ⟨_,u.mul t,v.mul g,by rw [cast_mul];exact w.mul hr h⟩

theorem BoundedLift.pow (hr : 0 ≤ R) (p : BoundedLift R e i X) (t : ℕ) :
    BoundedLift R e i (fun n => X n ^ t) := by
  induction t with
  | zero => simp only [pow_zero];exact .one _ _ _
  | succ t ih => simp only [pow_succ];exact ih.mul hr p

def Parameter (R : ℝ) (x : (n : ℕ) → RingAt n) : Prop :=
  ∃ c, ∀ n, ∃ p, reduce n p = x n ∧ Size R c (series p)

theorem BoundedLift.step (hr : 0 ≤ R) (jl : j ≠ l) (li : l ≠ i) (g : Parameter R x) :
    BoundedLift R e i (fun n => root (e j) (e l) (x n)) := by
  obtain ⟨a,g⟩ := g
  refine ⟨1+a,fun n => ?_⟩
  obtain ⟨z,b,h⟩ := g n
  let P : Matrix I I Z := 1 + Matrix.single j l z
  have d : Depth.Word 1 P := by simpa [P] using Depth.Word.step (s:=(1:Z)) j l jl z
  refine ⟨P,⟨Congruence.determinant d,Elementary.of_word d,_,Displays.elementary e jl z,
    by rw [push_root,b]⟩,?_,?_⟩
  · intro t
    simp [P,li]
  have eq : castM P = 1 + Matrix.single j l (series z) := by
    ext a b
    simp [P,castM,Matrix.single_apply,Matrix.one_apply,apply_ite series]
  rw [eq]
  exact (Bound.one R).add hr (.single (h.nonneg hr) _ _ h)

end WilliamsSSE.Paper.Saturation
end
