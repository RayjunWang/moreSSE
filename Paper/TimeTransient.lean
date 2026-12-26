import Paper.TimeOrderSet

/-! # Detecting transient vertices and evaluating both integral cuts -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Fast
open Polynomial
open Machine (Small)
open Machine.Bit
variable {X Y Z : Type} {n f g a b : X → ℕ}
variable {Γ : View X} {Δ : View Y} {Θ : View Z}
open Matrix Finset Williams Williams.PositiveDelay
open Recognize (labels)
namespace Reduction
variable {I J K : X → Type} [∀ x, Fintype (I x)] [∀ x, LinearOrder (I x)]
  [∀ x, Fintype (J x)] [∀ x, LinearOrder (J x)] [∀ x, Fintype (K x)] [∀ x, LinearOrder (K x)]
  {i j : ∀ x, I x} {o : ∀ x, J x} {P : ∀ x, I x → Prop}
variable {m k l : X → ℕ} {A : ∀ x, Matrix (I x) (I x) ℕ}
  {B : ∀ x, Matrix (J x) (J x) ℕ} {U T : ∀ x, Matrix (I x) (J x) ℤ}
  {F : ∀ x, Matrix (I x) (I x) ℤ} {V : ∀ x, Matrix (J x) (K x) ℤ}

theorem Vertex.other (p : Vertex Γ i) : Probe Γ (fun x j => j ≠ i x) := by
  intro Y Δ v j t
  exact (t.eq (p.pull v)).not

theorem Access.transientSet (p : Access Γ fun x => ints (A x)) (r : OrderSize Γ I) :
    Probe Γ (fun x j => j ∈ transient (ints (A x))) := by
  intro Y Δ v i t
  have q : Test Δ fun y => ∃ k < Fintype.card (I (v y)),
      0 < (ints (A (v y))^k * ints (A (v y))) (i y) (i y) := by
    apply (r.pull v).brief.some_lt
    intro Z Θ w k a h
    have b : Brief Θ k := ⟨a,(r.brief.short.pull (v.comp w)).mono fun z => (h z).le⟩
    have u := p.pull (v.comp w)
    have d := r.pull (v.comp w)
    exact (Signed.lit 0).lt (((u.pow b d).mul u d).get (t.pull w) (t.pull w))
  exact q.not.congr fun _ => by simp [transient]

theorem Access.first (p : Access Γ fun x => ints (A x)) (r : OrderSize Γ I) (s : Vertex Γ i) :
    Access Γ fun x => ints (firstFactor (A x) (i x)) := by
  suffices Access Γ (fun x => firstCut (ints (A x)) (i x)) from
    this.congr fun x => (ints_nat (cut_good (good_ints (A x)) (i x)).1).symm
  intro Y Δ v j k t u
  have b := u.val (r.pull v) (s.other.pull v)
  exact Signed.choose (p.pred r s v b) (Signed.choose (t.eq b) (.lit 1) (.lit 0)) (p v t b)

theorem Access.last (p : Access Γ fun x => ints (A x)) (r : OrderSize Γ I) (s : Vertex Γ i) :
    Access Γ fun x => ints (lastFactor (A x) (i x)) := by
  suffices Access Γ (fun x => lastCut (ints (A x)) (i x)) from
    this.congr fun x => (ints_nat (cut_good (good_ints (A x)) (i x)).2).symm
  intro Y Δ v j k t u
  have b := t.val (r.pull v) (s.other.pull v)
  exact Signed.choose (p.pred r s v u)
    (Signed.choose (p.pred r s v b) (p v b u) (.lit 0))
    (Signed.choose (b.eq u) (.lit 1) (.lit 0))

end Reduction

end WilliamsSSE.Paper.Fast
end
