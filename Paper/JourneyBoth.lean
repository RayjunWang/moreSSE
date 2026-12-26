import Paper.JourneyCheckLive

/-! # Removing all transient vertices before a recurrent query -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Machine
open Polynomial
variable {X Y Z : Type} {n f g a b : X → ℕ}
variable {Γ : View X} {Δ : View Y} {Θ : View Z}
open Matrix Williams Williams.PositiveDelay
namespace Journey
variable {m d r k l u v b c h : X → ℕ}
  {A : ∀ x, Matrix (Fin (m x)) (Fin (m x)) ℕ}
  {i j : ∀ x, Point (m x) (b x)}

theorem live_data (a : Data Γ A c) (t : Short Γ h) (g : Can Γ h)
    (s : ∀ x, m x+(Prescription.height (m x) (c x)+Prescription.height (m x) (c x)) ≤ h x) :
    ∃ r : X → ℕ, ∃ D : ∀ x, Matrix (Fin (r x)) (Fin (r x)) ℕ,
      Data Γ D h ∧ (∀ x, Components.Recurrent (D x)) ∧ ∀ x, Subdivision.SSE (A x) (D x) := by
  have d : Qty Γ m := ⟨a.order,a.dim⟩
  obtain ⟨w,e⟩ := pick d (d.height ⟨a.bits,a.width⟩) a.table check_live
    (fun x => find_live _ (a.bound x))
  refine ⟨w.order,fun x => natural (w.matrix x),⟨w.size.can,w.size.short,g,t,?_,?_⟩,
    fun x => (e x).2,fun x => ?_⟩
  · exact w.read.congr fun x => (ints_nat (e x).1).symm
  · intro x i j
    have y := (w.height x).weaken (s x) i j
    rwa [← ints_nat (e x).1,ints_apply,Int.natAbs_natCast] at y
  · have v := from_route (w.reach x)
    rw [w.initial,w.final,natural_ints] at v
    exact v.join (remove_pad _ (e x).1)

def reductionBound (m c : ℕ) := m+(Prescription.height m c + Prescription.height m c)

theorem Qty.total (a : Qty Γ m) (q : Qty Γ c) :
    Qty Γ fun x => reductionBound (m x) (c x) :=
  a.add ((a.height q).add (a.height q))

end Journey

end WilliamsSSE.Paper.Machine
end
