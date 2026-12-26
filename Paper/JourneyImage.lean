import Paper.JourneyKernel

/-! # A reachable nonsingular reduction for every nonempty input -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Machine
open Polynomial
variable {X Y Z : Type} {n f g a b : X → ℕ}
variable {Γ : View X} {Δ : View Y} {Θ : View Z}
open Matrix Williams Williams.PositiveDelay
namespace Journey
variable {m n r k l b d i j : ℕ} {F G H : Board m}

theorem via_image {A : Board r} {B : Board k} {U : Pivot.Z r k}
    (h : ImageBasis.Path m b A B U l) :
    ∃ e : r≤m, ∃ f : k≤m, Route False b (pad e e A) (pad f f B) := by
  induction h with
  | empty F h => exact ⟨h,h,Route.refl⟩
  | single R S p q w y => exact ⟨p,q,Route.step p q w y False.elim⟩
  | join _ _ u v =>
    obtain ⟨a,b,p⟩ := u
    obtain ⟨c,d,q⟩ := v
    exact ⟨a,d,p.trans q⟩

def radius (m c : ℕ) := ImageBasis.ladderBits m c ((m+c)*m) m

theorem radius_le (m c : ℕ) : c ≤ radius m c := by
  unfold radius ImageBasis.ladderBits ImageBasis.stepBits ImageBasis.coordBits
  omega

theorem ready {c : ℕ} (u : Pivot.Small c F) (t : 0<m) :
    ∃ r, ∃ e : r ≤ m, ∃ T : Board r, T.det ≠ 0 ∧ Found False (radius m c) F (pad e e T) := by
  obtain ⟨r,e,T,v,C,x⟩ := reaches_image u t
  obtain ⟨a,b,h⟩ := via_image x
  rw [pad_self] at h
  exact ⟨r,e,T,v,h.found (u.weaken (radius_le _ _))⟩

end Journey

end WilliamsSSE.Paper.Machine
end
