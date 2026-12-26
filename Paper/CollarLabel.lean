import Paper.CollarTrace

/-! # Reading a two-coordinate lift with a third, fixed coordinate -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Collar
open Williams WilliamsSSE.Bridge Polynomial
open Williams.Restriction Williams.Restriction.Stable Williams.Restriction.Truncation
open Williams.Layer Williams.Congruence Matrix
open Williams.StationaryTriangles Filter
open WilliamsSSE.Delay WilliamsSSE.Detection
open Factorial
variable {N k : ℕ} {I : Type} [Fintype I] [DecidableEq I]
variable {e : I ↪ ℕ} {v₀ : St (RingAt k)} {M : Type} [AddCommGroup M] [Module Z M]
  {P Q A B : Matrix I I Z} {g y : I → M}
open WilliamsSSE.Rotation (ids)
variable {V : M2} {W : M3} {b : Z}

theorem label {a : Matrix (Fin 2) Unit Z}
    (hn : 0 < N) (h : N < k)
    (u : Saturation.Lift ids v₀ V)
    (r : Relative (Truncation.aug (show 0<k by omega)) v₀)
    (arm : ∀ i j, reduce k (a i j)=0)
    {P Q : M3} {g y : Slot → M}
    (p₀ : Elementary.layer P 0 = 1) (p₁ : Model P g) (q₁ : Model Q y)
    (z : left V a * P = Q) (d : Marks.cols y (left V a) = g) :
    ∀ᶠ H : ℕ in atTop, ∀ {m : ℕ} (o : Fin m ≃ Site H Slot),
      (Layers.encode hn (Stack.toll N o P Q g y)).val = push (downgrade h.le) v₀ := by
  have t := u.low r.1
  have b := u.cut 2 fresh arm
  have v := diagonal_low t 0
  exact corrected hn h b r (lift_one v) (fold h v)
    (clean_left t u.det (b.low r.1)) p₀ p₁ q₁ z d


end WilliamsSSE.Paper.Collar
end
