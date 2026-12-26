import Paper.BilateralCodes
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Constructions

/-!
# Cylinder neighborhoods and continuity from a finite window
-/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Conjugacy
open scoped Classical
variable {G H K : Graph} {m n a b : ℕ}
variable [TopologicalSpace G.V] [DiscreteTopology G.V]
variable [TopologicalSpace H.V] [DiscreteTopology H.V]
open Topology Filter

omit [DiscreteTopology G.V] in
theorem coordinate (i : ℤ) : Continuous (fun x : G.X => x.val i) :=
  (continuous_apply i).comp continuous_subtype_val

theorem around (x : G.X) (k : ℤ) (m n : ℕ) :
    ∀ᶠ y in 𝓝 x, Window m n (shift x k) (shift y k) := by
  let U (i : ℤ) : Set G.X := {y | y.val (k+i) = x.val (k+i)}
  have hu (i : ℤ) : IsOpen (U i) :=
    (isOpen_discrete {x.val (k+i)}).preimage (coordinate _)
  have ha : IsOpen (⋂ i ∈ Finset.Icc (-(m:ℤ)) (n:ℤ), U i) :=
    isOpen_biInter_finset (fun i _ => hu i)
  have hx : x ∈ ⋂ i ∈ Finset.Icc (-(m:ℤ)) (n:ℤ), U i :=
    Set.mem_iInter₂.mpr (fun _ _ => rfl)
  filter_upwards [ha.mem_nhds hx] with y hy
  intro i l r
  exact (show y.val (k+i) = x.val (k+i) from
    Set.mem_iInter₂.mp hy i (Finset.mem_Icc.mpr ⟨l,r⟩)).symm

omit [DiscreteTopology H.V] in
theorem Code.Reads.continuous {C : Code G H} (h : C.Reads m n) :
    Continuous C.e := by
  have u : Continuous (fun x => (C.e x).val) := by
    apply continuous_pi
    intro i
    rw [continuous_iff_continuousAt]
    intro x
    exact tendsto_const_nhds.congr' ((around x i m n).mono
      (fun y w => h.at_time x y i w))
  exact u.subtype_mk (fun x => (C.e x).property)

end WilliamsSSE.Paper.Conjugacy
end
