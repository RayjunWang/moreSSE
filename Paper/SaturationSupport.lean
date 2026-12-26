import Paper.SaturationParam

/-! # Supporting the word and its inverse on three of the marks -/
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

def Support (e : I ↪ ℕ) (i : I) : Prop := ∀ a, a < 3 → ∃ j, e j = a ∧ j ≠ i

omit [DecidableEq I] in
theorem support (h : 4 ≤ Fintype.card I) : ∃ e : I ↪ ℕ, ∃ i, Support e i := by
  let d := Fintype.equivFin I
  let e : I ↪ ℕ := d.toEmbedding.trans Fin.valEmbedding
  let g (n : ℕ) (l : n < Fintype.card I) := d.symm ⟨n,l⟩
  have eq (n l) : e (g n l) = n := by simp [e,g]
  refine ⟨e,g 3 h,fun a ha => ⟨g a (by omega),eq a _,?_⟩⟩
  intro t
  have q := congrArg e t
  rw [eq,eq] at q
  omega

def Both (R : ℝ) (e : I ↪ ℕ) (i : I) (X : (n : ℕ) → St (RingAt n)) : Prop :=
  BoundedLift R e i X ∧ BoundedLift R e i (fun n => (X n)⁻¹)

namespace Both

theorem inv (p : Both R e i X) : Both R e i (fun n => (X n)⁻¹) :=
  ⟨p.2,by simpa only [inv_inv] using p.1⟩

theorem mul (hr : 0 ≤ R) (p : Both R e i X) (q : Both R e i Y) :
    Both R e i (fun n => X n * Y n) :=
  ⟨p.1.mul hr q.1,by simp only [_root_.mul_inv_rev];exact q.2.mul hr p.2⟩

theorem step (hr : 0 ≤ R) (g : Support e i) {a b : ℕ} (ha : a < 3)
    (hb : b < 3) (ne : a ≠ b) (p : Parameter R x) :
    Both R e i (fun n => root a b (x n)) := by
  obtain ⟨j,rfl,_⟩ := g a ha
  obtain ⟨l,rfl,t⟩ := g b hb
  have u : j ≠ l := fun v => ne (congrArg e v)
  exact ⟨.step hr u t p,by simp only [← rneg ne];exact .step hr u t p.neg⟩

theorem change (hr : 0 ≤ R) (g : Support e i) {a b : ℕ} (ha : a < 3)
    (hb : b < 3) (ne : a ≠ b) (p : Parameter R x) (q : Parameter R y) :
    Both R e i (fun n => swap a b (x n) (y n)) := by
  have t := step hr g ha hb ne p
  exact (mul hr (mul hr t (step hr g hb ha ne.symm q.neg)) t)

end Both

end WilliamsSSE.Paper.Saturation
end
