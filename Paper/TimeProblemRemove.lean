import Paper.TimeProblemSize

/-! # Polynomial time for the full sequence of transient deletions -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Fast
open Polynomial
open Machine (Small)
open Machine.Bit
variable {X Y Z : Type} {n f g a b : X → ℕ}
variable {Γ : View X} {Δ : View Y} {Θ : View Z}
open Matrix Finset Williams Williams.PositiveDelay
open Prescription (Stage Width height total)
namespace Reduction
variable {C D : X → Problem} {d r k : X → ℕ}

theorem Ready.run (p : Ready Γ C) (s : Brief Γ n) : Ready Γ fun x => (C x).run (n x) := by
  obtain ⟨a,b,h,t,q⟩ := p.sizes
  have d : Short Γ fun x => (C x).dim :=
    p.input.rows.brief.short.add p.input.cols.brief.short
  refine Ready.read ?_ (d.mono fun x => ((q x).run (n x)).dim)
  refine s.iterate (u:=fun x i => ((C x).run i).code) p.build ?_ ?_
  · intro Y o i _
    exact code_bound (C:=fun y => (C (o y)).run (i y)) (d.after o) (h.after o) (t.after o)
      (fun y => (q _).run _)
  intro Y Δ v i _ _ w
  have e : Ready Δ (fun y => (C (v y)).run (i y)) :=
    .read w ((d.pull v).mono fun y => ((q _).run _).dim)
  exact e.step

theorem Ready.remove (p : Ready Γ C) (s : Brief Γ n) (b : ∀ x, (C x).dim ≤ n x) :
    Test Γ fun x => Prescription.remove (Prescription.relabel Stair.test) (n x)
      (C x).A (C x).B (C x).U = true :=
  (p.run s).classes.congr fun x => by rw [Problem.computed _ _ (b x)]

end Reduction

end WilliamsSSE.Paper.Fast
end
