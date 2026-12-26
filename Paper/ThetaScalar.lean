import Paper.DilationUnit

/-! # The self-character of multiplication by a scalar on a cyclic module -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Theta
open Williams WilliamsSSE.Bridge Polynomial Finset
open Williams.Restriction Williams.Restriction.Stable Williams.Congruence Matrix
open Williams.Congruence.Slots Williams.Restriction.Truncation
open WilliamsSSE.Rotation
open Williams.Layer Williams.PositiveDelay
open Renewal _root_.WilliamsSSE.Paper.Dilation Dilation.Scalar Layers
variable {k c m N : ℕ} {f u v a g : Z}

structure Chart (f : Z) where
  n : ℕ
  A : Matrix (Fin n) (Fin n) ℤ
  x : Fin n → Space f
  model : Model (turn A) x

theorem chart_exists (q : f.coeff 0=1) : Nonempty (Chart f) := by
  obtain ⟨H,h⟩ := Delay.fits (Renewal.based q)
  let o := (Fintype.equivFin (Delay.Site H (Fin 2))).symm
  exact ⟨⟨_,_,_,Calm.numbered (Delay.model h (diagonal_model f)) o⟩⟩

def chart (q : f.coeff 0=1) : Chart f := Classical.choice (chart_exists q)

def theta (N : ℕ) (q : f.coeff 0=1) (u : Z) : SG.Vector N :=
  price (SG.rule N) (chart q).A (chart q).A
    (times (Renewal.red f u) ∘ (chart q).x) (chart q).x

theorem unit (e : u*v=1+a*f) : Function.Bijective (times (Renewal.red f u)) := by
  apply times_bij (v:=Renewal.red f v)
  rw [← map_mul,e,map_add,map_one,map_mul,Renewal.vanishes,mul_zero,add_zero]

theorem value (N : ℕ) (q : f.coeff 0=1) (s : Function.Bijective (times (Renewal.red f u)))
    {A : Matrix (Fin m) (Fin m) ℤ} {x : Fin m → Space f} (h : Model (turn A) x) :
    price (SG.rule N) A A (times (Renewal.red f u) ∘ x) x=theta N q u :=
  Phase.same_bill N _ h (chart q).model (Phase.names_model h s)
    (Phase.names_model (chart q).model s)

theorem encode_theta (hn : 0 < N) (h : N < k) (q : f.coeff 0=1) (e : u*v=1+a*f)
    (t : Lifts ids (k+k) (diag f) (diag f) (times (Renewal.red f u) ∘ marks f) (marks f)) :
    (encode hn (theta N q u)).val =
      push (downgrade (show N ≤ k+k by omega)) (t.relative (by omega)) :=
  compare_action hn h (Renewal.based q) (diagonal_model f) (unit e) t (chart q).model


end WilliamsSSE.Paper.Theta
end
