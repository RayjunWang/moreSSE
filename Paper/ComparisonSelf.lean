import Paper.ComparisonPad

/-! # The self-character on any presentation of a fixed stationary module -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Layers

open Williams Williams.Restriction Williams.Restriction.Stable
open Williams.Restriction.Truncation Williams.Layer Williams.StationaryTriangles
open WilliamsSSE.Bridge WilliamsSSE.Rotation WilliamsSSE.Detection
open Matrix Polynomial Filter WilliamsSSE.Delay
variable {N k : ℕ} {I : Type} [Fintype I] [DecidableEq I] {e : I ↪ ℕ}
  {M : Type} [AddCommGroup M] [Module Z M]
  {P Q : Matrix I I Z} {g f : I → M}

theorem compare_action (hn : 0 < N) (h : N < k)
    (c : Elementary.layer P 0 = 1) (r : Model P g)
    {φ : M →ₗ[Z] M} (v : Function.Bijective φ)
    (t : Lifts e (k+k) P P (φ ∘ g) g)
    {m : ℕ} {A : Matrix (Fin m) (Fin m) ℤ} {a : Fin m → M} (s : Model (turn A) a) :
    (encode hn (price (SG.rule N) A A (φ ∘ a) a)).val =
      push (downgrade (show N ≤ k+k by omega)) (t.relative (by omega)) := by
  obtain ⟨j,w⟩ := fits c
  obtain ⟨H,p,l⟩ := ((compare_any hn h c c (Phase.names_model r v) r t).and
    (eventually_ge_atTop j)).exists
  let o := (Fintype.equivFin (Site H I)).symm
  have q := Calm.numbered (Delay.model (w.mono l) r) o
  have eq := p o
  rw [Stack.toll,Phase.name_levels,
    Phase.same_bill N φ q s (Phase.names_model q v) (Phase.names_model s v)] at eq
  exact eq

end WilliamsSSE.Paper.Layers
end
