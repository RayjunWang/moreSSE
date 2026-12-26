import Paper.Comparison

/-! # Removing the dimension condition by adding an identity summand -/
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

theorem pad_based (c : Elementary.layer P 0 = 1) :
    Elementary.layer (Joint.diagBlock P trivialMatrix) 0 = 1 := by
  change Elementary.aug.mapMatrix (Joint.diagBlock P trivialMatrix) = 1
  change Elementary.aug.mapMatrix P = 1 at c
  rw [Joint.map,c,show trivialMatrix = 1 from rfl,map_one]
  exact Matrix.fromBlocks_one

theorem compare_any (hn : 0 < N) (h : N < k)
    (c : Elementary.layer P 0 = 1) (b : Elementary.layer Q 0 = 1)
    (r : Model P g) (s : Model Q f) (t : Lifts e (k+k) P Q g f) :
    ∀ᶠ H : ℕ in atTop, ∀ {m : ℕ} (o : Fin m ≃ Site H I),
      (encode hn (Stack.toll N o P Q g f)).val =
        push (downgrade (show N ≤ k+k by omega)) (t.relative (by omega)) := by
  let z := canonical trivialMatrix
  let u := identityLift (k+k) (z:=1) (map_one _)
  have p := comparison hn h (pad_based c) (pad_based b) (Joint.model r z)
    (Joint.model s z) (by simp) (Joint.lift t u)
  obtain ⟨i,w⟩ := fits c
  obtain ⟨j,y⟩ := fits b
  obtain ⟨l,v⟩ := fits identity_based
  filter_upwards [p,eventually_ge_atTop i,eventually_ge_atTop j,eventually_ge_atTop l]
    with H a hi hj hl
  intro m o
  let d := (Fintype.equivFin (Site H (Fin 4))).symm
  have q := v.mono hl
  have pe : Stack.toll N d trivialMatrix trivialMatrix
      (generators trivialMatrix) (generators trivialMatrix) = 0 :=
    price_refl _ (Calm.numbered (Delay.model q z) d)
  have eq := a (Stack.number o d)
  rw [Stack.block_toll _ _ _ (w.mono hi) (y.mono hj) q q r s z z,pe,add_zero,
    Joint.multiply,identity_relative,mul_one] at eq
  exact eq

end WilliamsSSE.Paper.Layers
end
